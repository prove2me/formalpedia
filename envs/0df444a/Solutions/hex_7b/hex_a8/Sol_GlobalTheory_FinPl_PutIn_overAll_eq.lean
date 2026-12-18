-- Prove2me | solution 1 for GlobalTheory.FinPl.PutIn.overAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:36:18.756325+00:00
-- url     : https://prove2.me/submissions/f836ce3b-b674-4915-9d9a-5fc0a103ffcd

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrOfMulEqZero
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorOrthogonalIdempotentsStatement
import Definitions.hex_10.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelCompIdempotentSplitTensorStatement
import Definitions.hex_e8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelRestrictedTensorFixedHalfStatement
import Definitions.hex_71.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DatumListConsEqIdempotentTensorStatement
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointIdempotentsOrthogonalSumPlacesStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PutInSplitPlacesDatumProductOnHalf
import Theorems.hex_20.hex_06.Thm_GlobalTheory_FinPl_PutIn_overAll_cons_iff
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_FinPl_PutIn_sb_of_overAll
import Theorems.hex_08.hex_08.Thm_GlobalTheory_FinPl_PutIn_mem_latO_at_iff
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_FinPl_PutIn_datJ_nil
import Theorems.hex_e3.hex_cb.Thm_GlobalTheory_FinPl_PutIn_datJ_SB
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_6b.hex_f9.Thm_GlobalTheory_FinPl_PutIn_eSum_cons
import Theorems.hex_33.hex_82.Thm_GlobalTheory_FinPl_PutIn_eSum_mul
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_FinPl_PutIn_tensR_apply
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PlaceModelSum_idem_smul_latO
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_48.hex_01.Thm_GlobalTheory_T_datum_list_cons_eq_idempotent_tensor
import Theorems.hex_b9.hex_4d.Thm_GlobalTheory_T_isPlaceModel_comp_idempotentSplitTensor
import Theorems.hex_1e.hex_f3.Thm_GlobalTheory_T_place_model_restricted_tensor_fixed_half
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PutIn
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
namespace GlobalTheory.FinPl.PutIn
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (p : ι → SplitPt D k) {S T : HSp D} (α : ∀ i, Frame (p i) S n')
    (β : ∀ i, Frame (p i) T n) (Ψ : ι → Matrix n n' k → ℂ) (LS : Lat S) (LT : Lat T) (hSD : IsSelfDualC S LS)
    (hTD : IsSelfDualC T LT) (horth : ∀ i j, i ≠ j → (p i).e * (p j).e = 0) (f : WO S T → ℂ) :
    ∀ J : List ι, J.Nodup → ∀ (f' : WO S T → ℂ) (Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)),
      IsPlaceModel ψ (symplO S T) (heisO ψ S T) (eSum p J) (latO S T (LS : Set _) (LT : Set _) fun _ => True) 1 f Tm →
      OverAll ψ α β LS LT Ψ J f f' → f' = Tm (datJ p α β Ψ J) := by
  intro J
  induction J with
  | nil =>
    intro _ f' Tm hTm h
    have h1 : f' = f := h
    rw [h1, datJ_nil p α β Ψ (latO S T (LS : Set _) (LT : Set _) fun _ => True), ← hTm.vac, one_smul]
    rfl
  | cons i J ih =>
    intro hJ f' Tm hTm h
    obtain ⟨g, hg, hO⟩ := (overAll_cons_iff ψ α β LS LT Ψ i J f f').1 h
    have hJ' := List.nodup_cons.1 hJ
    have hort : ∀ j ∈ J, (p i).e * (p j).e = 0 := fun j hj => horth i j fun h => hJ'.1 (h ▸ hj)
    have hmul : eSum p J * (p i).e = 0 := eSum_mul p _ J fun j hj => by rw [mul_comm]; exact hort j hj
    have hstab : ∀ u ∈ (latO S T (LS : Set _) (LT : Set _) fun _ => True), (p i).e • u ∈ (latO S T (LS : Set _) (LT : Set _) fun _ => True) :=
      fun u hu => GlobalTheory.PlaceModelSum.idem_smul_latO (p i).split.1 hu
    rw [eSum_cons, add_comm] at hTm
    have hA := GlobalTheory.T.isPlaceModel_comp_idempotentSplitTensor D ψ S T (eSum p J) (p i).e _ f Tm hmul (p i).split.1 hstab hTm
    have hg' : g = Tm (tens (p i).e (datJ p α β Ψ J) (halfInd (p i).e (latO S T (LS : Set _) (LT : Set _) fun _ => True))) :=
      ih hJ'.2 g _ hA hg
    have hSBJ := datJ_SB p α β Ψ LS LT hSD hTD horth J hJ'.2
      (sb_of_overAll ψ α β LS LT Ψ f J g hg)
    have hcmp : ∀ t, IsHalf (p i).e t → (t ∈ latO S T (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) (· = (p i).v) ↔
        t ∈ latO S T (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) fun _ => True) :=
      fun t ht => mem_latO_at_iff (p i) (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) t ht
    have hB := GlobalTheory.T.place_model_restricted_tensor_fixed_half D ψ S T (eSum p J) (p i).e (latO S T (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) fun _ => True)
      (latO S T (LS : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) (· = (p i).v)) (datJ p α β Ψ J) f Tm
      hmul (p i).split.1 hstab hcmp hSBJ hTm
    rw [← hg'] at hB
    rw [hO.2.2.2.2.2 _ hB, LinearMap.comp_apply, tensR_apply, GlobalTheory.T.datum_list_cons_eq_idempotent_tensor D k ι p n n' S T α β Ψ i J hJ'.1 hort]
end GlobalTheory.FinPl.PutIn
