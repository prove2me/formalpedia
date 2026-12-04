-- Prove2me | solution 1 for GlobalTheory.latSum_transport_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:58:17.432885+00:00
-- url     : https://prove2.me/submissions/409df8fc-4626-4509-abf7-3a4587e6a08b

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_f9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlkDetEqDB
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type} [Field E] [NumberField E] {H H₂ M : Type} [AddCommGroup H] [Module (𝓞 E) H]
    [AddCommGroup H₂] [Module (𝓞 E) H₂] [AddCommMonoid M] (e : H ≃ₗ[𝓞 E] H₂) (A B : Submodule (𝓞 E) H)
    (A₂ B₂ : Submodule (𝓞 E) H₂) (hA : ∀ x, e x ∈ A₂ ↔ x ∈ A) (hB : ∀ x, e x ∈ B₂ ↔ x ∈ B) (G : H → M) (F₂ : H₂ → M)
    (hG : ∀ x x', x - x' ∈ B → G x = G x') (hF : ∀ x, F₂ (e x) = G x) : latSum A₂ B₂ F₂ = latSum A B G := by
  have hAm : A.map (e : H →ₗ[𝓞 E] H₂) = A₂ := by
    ext y
    rw [Submodule.mem_map_equiv, ← hA, e.apply_symm_apply]
  let eA : ↥A ≃ₗ[𝓞 E] ↥A₂ := e.ofSubmodules A A₂ hAm
  have heA : ∀ x : A, ((eA x : A₂) : H₂) = e x := fun x => rfl
  have hBm : (B.comap A.subtype).map (eA : ↥A →ₗ[𝓞 E] ↥A₂) = B₂.comap A₂.subtype := by
    ext y
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.subtype_apply, ← hB, ← heA, eA.apply_symm_apply]
  let q := Submodule.Quotient.equiv (B.comap A.subtype) (B₂.comap A₂.subtype) eA hBm
  unfold latSum
  rw [← finsum_comp_equiv q.toEquiv]
  refine finsum_congr fun z => ?_
  set r := Function.surjInv (Submodule.Quotient.mk_surjective (B.comap A.subtype)) z with hr
  set r₂ := Function.surjInv (Submodule.Quotient.mk_surjective (B₂.comap A₂.subtype)) (q.toEquiv z) with hr₂
  have h1 : Submodule.Quotient.mk r = z := Function.surjInv_eq _ z
  have h2 : Submodule.Quotient.mk r₂ = q z := Function.surjInv_eq _ _
  have h3 : q z = Submodule.Quotient.mk (eA r) := by
    rw [← h1]; rfl
  rw [h3, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, heA] at h2
  have h4 : (r₂ : H₂) = e (e.symm r₂) := (e.apply_symm_apply _).symm
  rw [h4, hF]
  apply hG
  rw [← hB, map_sub, ← h4]
  exact h2
end GlobalTheory
