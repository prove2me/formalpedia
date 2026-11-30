-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:09:19.51684+00:00
-- url     : https://prove2.me/submissions/daf9f369-9e96-4a03-8b00-1f596f21b57c

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Theorems.hex_02.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__norm_le_one_iff_val_0f8871ec6817
import Theorems.hex_81.hex_dc.Thm_P2M_Formalism_BasicNotions_Examples__resChar_mem__298c74ce5244
import Theorems.hex_47.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__mem_intW_iff_e93ada1b3216
import Theorems.hex_f0.hex_14.Thm_P2M_Formalism_BasicNotions_Examples__exists_lamExt_58dcdd629070
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_embAt_8f0e67d1d296


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) [Fact (D.what₂.places.resChar w).Prime] :
    ∃ (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w])
      (iL : D.what₂.LL →+* ℂ_[D.what₂.places.resChar w]),
      (∀ x, ∃ hx : D.what₂.embLL x ∈ algebraicClosure ℚ ℂ, iL x = lam ⟨D.what₂.embLL x, hx⟩) ∧
      ∀ x, x ∈ intW D.what₂.places w ↔ ‖iL x‖ ≤ 1 := by
  obtain ⟨φ, hφ⟩ := LB.exists_embAt (l := D.what₂.places.resChar w) (D.plEq w) (resChar_mem' D w)
  let iL := (algebraMap (PadicAlgCl (D.what₂.places.resChar w)) ℂ_[D.what₂.places.resChar w]).comp φ
  have hn : ∀ x, ‖iL x‖ = ‖φ x‖ := fun x => PadicComplex.norm_extends _ (φ x)
  obtain ⟨lam, hl⟩ := exists_lamExt D.what₂.embLL iL
  refine ⟨lam, iL, hl, fun x => ?_⟩
  rw [mem_intW_iff, hn]
  refine (norm_le_one_iff_val φ _ (fun y => ?_) hφ x).symm
  have hi : IsIntegral ℤ (φ (y : D.what₂.LL)) := (RingOfIntegers.isIntegral_coe y).map φ.toIntAlgHom
  have h2 := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl (D.what₂.places.resChar w)))
    ).isIntegral_iff_v_le_one.mp hi.tower_top
  exact_mod_cast (show ‖φ (y : D.what₂.LL)‖₊ ≤ 1 from h2)
end Formalism.BasicNotions.Examples₂
