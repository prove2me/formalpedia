-- Prove2me | solution 1 for GlobalTheory.IntegralDualSlope.muMaxDual_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:41:18.277209+00:00
-- url     : https://prove2.me/submissions/c44481ff-8489-4f99-b872-071a806c44d0

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatHermHermUnitAniso
import Definitions.hex_96.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonnegStatement
import Definitions.hex_0d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MuMaxNonposOfLcvNonneg
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualFormInvMemSubfield
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvMulVecStarMemDual
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlope
import Theorems.hex_09.hex_5b.Thm_GlobalTheory_IntegralDualSlope_dotProduct_mem_one
import Theorems.hex_de.hex_ec.Thm_GlobalTheory_IntegralDualSlope_coordDual_spec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_37.hex_6c.Thm_GlobalTheory_DualInt_dual_form_integral
import Theorems.hex_bf.hex_0c.Thm_GlobalTheory_T_hermitian_lattice_covolume_nonneg
import Theorems.hex_b7.hex_74.Thm_GlobalTheory_isRatHerm_dualFrame
import Theorems.hex_fb.hex_aa.Thm_GlobalTheory_muMax_nonpos_of_lcv_nonneg
import Theorems.hex_d4.hex_48.Thm_GlobalTheory_ratHerm_herm_unit_aniso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.IntegralDualSlope
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IntegralDualSlope
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (K0 : Subfield K),
      IsCMSub K0 → ∀ v0 : InfinitePlace K, IsConjAt v0 →
      ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ),
      IsRatHerm K0 H X → ∀ M : Submodule (𝓞 K) (Fin n → K), Submodule.IsLattice K M →
      Formalism.HermitianLatticesTheory.dual (hform H) M ≤ M → 0 < n → (Formalism.L2.DIV.toHLat X M).muMaxDual ≤ 0 := by
  intro K _ _ _ _ K0 hK0 v0 hv0 n H X hH M hM hle hn
  have hX : ∀ v, IsUnit (X v).det := fun v => (hH.2 v).1
  obtain ⟨hfg, hne, heq⟩ := coordDual_spec hn M hM X hX
  obtain ⟨hherm, hdet, -⟩ := GlobalTheory.ratHerm_herm_unit_aniso K K0 v0 hv0 n 0 H X hH
  have hG := GlobalTheory.isRatHerm_dualFrame K K0 n H X hH
  have hint := GlobalTheory.DualInt.dual_form_integral K n H hherm hdet M hle
  have key := GlobalTheory.muMax_nonpos_of_lcv_nonneg K (Formalism.L2.DIV.toHLat (Formalism.HN.dualFrame X) (coordDual M))
    (Formalism.HN.DualPolygon.dualFrame_unit X hX) hfg hne (fun N hN _ => by
      have hNfg : Submodule.FG (N : Submodule (𝓞 K) (Fin n → K)) :=
        (hfg.of_le hN)
      exact GlobalTheory.T.hermitian_lattice_covolume_nonneg K K0 hK0 v0 hv0 n _ _ hG N hNfg (fun y hy y' hy' =>
        hint y y' (dotProduct_mem_one (hN hy)) (dotProduct_mem_one (hN hy'))))
  exact heq.symm.trans_le key
end GlobalTheory.IntegralDualSlope
