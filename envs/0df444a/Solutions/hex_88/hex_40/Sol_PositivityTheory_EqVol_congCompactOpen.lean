-- Prove2me | solution 1 for PositivityTheory.EqVol.congCompactOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:56.300803+00:00
-- url     : https://prove2.me/submissions/7a8169b6-f73c-4b4c-aed3-1a3f2a9edfb0

import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_04.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_PHypPairExists
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.SA
namespace PositivityTheory.EqVol
theorem _root_.solution : CongCompactOpen := by
  intro R _ _ _ _ N Λ Λ' hc ho ho' ⟨u, hu⟩
  have tube : ∀ (φ : GL (Fin N) R → Matrix (Fin N) (Fin N) R) (T : Set (Fin N → R)), Continuous φ → IsOpen T →
      IsOpen {g | ∀ x ∈ Λ, φ g *ᵥ x ∈ T} := by
    intro φ T hφ hT
    rw [isOpen_iff_mem_nhds]
    intro g hg
    refine hc.eventually_forall_of_forall_eventually (P := fun g x => φ g *ᵥ x ∈ T) fun x hx => ?_
    have : Continuous fun p : GL (Fin N) R × (Fin N → R) => φ p.1 *ᵥ p.2 :=
      (hφ.comp continuous_fst).matrix_mulVec continuous_snd
    exact this.continuousAt.preimage_mem_nhds (hT.mem_nhds (hg x hx))
  have hinv : ∀ (g : GL (Fin N) R) x, ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) *ᵥ
      ((g : Matrix (Fin N) (Fin N) R) *ᵥ x) = x := fun g x => by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hopen : IsOpen (congGrp Λ Λ' : Set (GL (Fin N) R)) := by
    have := ((tube (fun g => g) Λ Units.continuous_val ho).inter
      (tube (fun g => ((g⁻¹ : GL (Fin N) R) : Matrix _ _ R)) Λ Units.continuous_coe_inv ho)).inter
      (tube (fun g => (g : Matrix _ _ R) - 1) Λ' (Units.continuous_val.sub continuous_const) ho')
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_setOf_eq, sub_mulVec, one_mulVec]
    constructor
    · intro hg
      exact ⟨⟨fun x hx => (hg.1 x).1 hx, fun x hx => ((congGrp Λ Λ').inv_mem hg).1 x |>.1 hx⟩, hg.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x => ⟨h1 x, fun hx => hinv g x ▸ h2 _ hx⟩, h3⟩
  refine ⟨?_, hopen⟩
  let C : Set (Matrix (Fin N) (Fin N) R) :=
    (fun y : Fin N → Fin N → R => Matrix.of fun i j => ((u⁻¹ : Rˣ) : R) * y j i) '' Set.univ.pi fun _ => (Λ : Set _)
  have hC : IsCompact C := (isCompact_univ_pi fun _ => hc).image
    (continuous_matrix fun i j => by simp only [Matrix.of_apply]; fun_prop)
  have hmem : ∀ g ∈ congGrp Λ Λ', (g : Matrix (Fin N) (Fin N) R) ∈ C := fun g hg =>
    ⟨fun j => (g : Matrix (Fin N) (Fin N) R) *ᵥ Pi.single j (u : R), fun j _ => (hg.1 _).1 (hu j), by
      ext i j
      simp only [Matrix.of_apply, mulVec, dotProduct_single]
      rw [mul_comm, Units.mul_inv_cancel_right]⟩
  have hK : IsCompact ((Units.embedProduct (Matrix (Fin N) (Fin N) R)) ⁻¹' (C ×ˢ (MulOpposite.op '' C))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage (hC.prod (hC.image MulOpposite.continuous_op))
  exact hK.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hopen) fun g hg =>
    ⟨hmem g hg, _, hmem _ ((congGrp Λ Λ').inv_mem hg), rfl⟩
end PositivityTheory.EqVol
