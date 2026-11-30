-- Prove2me | solution 1 for GlobalTheory.PlaceBridge.exists_mulEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:32:12.755131+00:00
-- url     : https://prove2.me/submissions/53cff93a-b5f2-4ee0-a79d-376932aab3fb

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_PlaceBridge_denseRange_embedding
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_PlaceBridge_norm_eq_of_le_one_iff
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_PlaceBridge_exists_algEquiv
import Theorems.hex_7d.hex_43.Thm_GlobalTheory_PlaceBridge_algEquiv_ext
import Theorems.hex_ff.hex_59.Thm_GlobalTheory_PlaceBridge_mem_GK_iff
import Theorems.hex_c1.hex_a8.Thm_GlobalTheory_PlaceBridge_exists_restrict
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {j : Ω →+* PadicAlgCl l}
namespace GlobalTheory.PlaceBridge
theorem _root_.solution (hA : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) (K : Loc.FinExt l)
    (hK : K.1 = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x))) :
    ∃ e : ↥(Dec (F := E) A) ≃* ↥(Loc.GK K), Continuous e ∧ Continuous e.symm ∧
      ∀ (g : ↥(Dec (F := E) A)) (x : Ω),
        ((e g : ↥(Loc.GK K)) : Loc.GQ l) (j x) = j ((g : Ω ≃ₐ[E] Ω) x) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hd : DenseRange j := denseRange_embedding j
  choose r hr hr' using fun τ : ↥(Loc.GK K) => exists_restrict hA τ.1 ((mem_GK_iff K hK τ.1).1 τ.2)
  let ρ : ↥(Loc.GK K) →* ↥(Dec (F := E) A) := MonoidHom.mk' (fun τ => ⟨r τ, hr τ⟩) fun σ τ => by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply j.injective
    change j (r (σ * τ) x) = j (r σ (r τ x))
    rw [← hr', ← hr', ← hr']
    rfl
  have hρ : ∀ (τ : ↥(Loc.GK K)) (x : Ω), (τ : Loc.GQ l) (j x) = j ((ρ τ : Ω ≃ₐ[E] Ω) x) := hr'
  have hinj : Function.Injective ρ := fun σ τ h =>
    Subtype.ext (algEquiv_ext hd fun x => by rw [hρ, hρ, h])
  have hsurj : Function.Surjective ρ := fun g => by
    obtain ⟨τ, hτ⟩ := exists_algEquiv j (j.comp (g : Ω ≃ₐ[E] Ω).toRingEquiv.toRingHom) hd
      (norm_eq_of_le_one_iff _ _ fun x => by
        rw [← hA]
        exact ((hA _).symm.trans (apply_mem_iff_of_mem_Dec g.2 x)).symm)
    have hτ' : ∀ x, τ (j x) = j ((g : Ω ≃ₐ[E] Ω) x) := hτ
    refine ⟨⟨τ, (mem_GK_iff K hK τ).2 fun x => by rw [hτ', AlgEquiv.commutes]⟩, ?_⟩
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply j.injective
    rw [← hρ, hτ']
  have hc : Continuous ρ := by
    refine continuous_induced_rng.2 ?_
    refine continuous_of_continuousAt_one ((Dec (F := E) A).subtype.comp ρ) ?_
    intro s hs
    rw [map_one, krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨L, hL, hsub⟩ := hs
    let b := Module.finBasis E L
    have hi : ∀ i, ∀ᶠ τ : ↥(Loc.GK K) in nhds 1, (τ : Loc.GQ l) (j (b i)) = j (b i) := fun i =>
      ((stabilizer_isOpen_of_isIntegral (K := ℚ_[l]) (j (b i))).preimage
        continuous_subtype_val).mem_nhds (show ((1 : ↥(Loc.GK K)) : Loc.GQ l) • j (b i) = j (b i) from rfl)
    rw [Filter.mem_map]
    filter_upwards [Filter.eventually_all.2 hi] with τ hτ
    apply hsub
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : ((ρ τ : Ω ≃ₐ[E] Ω).toLinearMap.comp L.val.toLinearMap) = L.val.toLinearMap :=
      b.ext fun i => j.injective ((hρ τ _).symm.trans (hτ i))
    exact LinearMap.congr_fun this ⟨x, hx⟩
  have := K.2
  have : CompactSpace ↥(Loc.GK K) :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K.1).isCompact
  let e := MulEquiv.ofBijective ρ ⟨hinj, hsurj⟩
  refine ⟨e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hc, hc,
    fun g x => ?_⟩
  rw [hρ]
  exact congrArg (fun g : ↥(Dec (F := E) A) => j ((g : Ω ≃ₐ[E] Ω) x)) (e.apply_symm_apply g)
end GlobalTheory.PlaceBridge
