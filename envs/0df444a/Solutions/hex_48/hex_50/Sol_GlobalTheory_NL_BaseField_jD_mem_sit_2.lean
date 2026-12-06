-- Prove2me | solution 2 for GlobalTheory.NL.BaseField.jD_mem_sit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:17:17.428329+00:00
-- url     : https://prove2.me/submissions/facdea61-45ca-4f2c-ae8d-d23460adb99a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
import Definitions.hex_63.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeSpan
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SepOfHausdorff
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_NL_BaseField_ker_transfer
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_NL_BaseField_jD_mem
import Theorems.hex_83.hex_6b.Thm_GlobalTheory_WachTensor_descends
import Theorems.hex_44.hex_de.Thm_GlobalTheory_WachTensor_map_ne_top
import Theorems.hex_79.hex_4f.Thm_P2M_GlobalTheory_WachTensor__RW_surjective_18418cb560b9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.BaseField
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K K' : FinExt l} {s : ℕ} {LL : FinExt l}
  {h : Good K s LL} {h' : Good K' s LL}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))}
  {W' : LocWach (P.PD K') ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K'))}
  (E : EtSit P AI K s LL h W) (E' : EtSit P AI K' s LL h' W') (T : Lt K LL) (T' : Lt K' LL)
set_option maxHeartbeats 800000
namespace GlobalTheory.NL.BaseField
theorem _root_.solution (h0 : K0 K = K0 K') (hE : ∀ x, ∃ x', E'.tie.ioE x' = E.tie.ioE x)
    (e : ↥T.L.T →ₗ[↥(OL LL)] ↥T'.L.T)
    (he : ∀ (g : ↥(GK K)) (g' : ↥(GK K')), (g : GQ l) = g' → ∀ t, e (T.actT g t) = T'.actT g' (e t))
    (x : W.DD T) : ∃ x', E'.tie.jD T' x' =
      TensorProduct.map (LinearMap.id : RW LL →ₗ[↥(OL LL)] RW LL) e (E.tie.jD T x) :=
  jD_mem E.tie E'.tie (descends E') (map_ne_top E) (φRW_surjective LL) hE T T' e (fun g' hg' =>
    (ker_transfer W W' h h0 g' hg').imp fun g hg => ⟨hg.1, congrArg (AI.gRW LL) hg.2, he g g' hg.2⟩) x
end GlobalTheory.NL.BaseField
