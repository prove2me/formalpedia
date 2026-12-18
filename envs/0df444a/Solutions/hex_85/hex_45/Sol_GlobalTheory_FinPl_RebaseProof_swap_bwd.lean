-- Prove2me | solution 1 for GlobalTheory.FinPl.RebaseProof.swap_bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:40:11.832322+00:00
-- url     : https://prove2.me/submissions/b3e82280-9425-49a7-a22e-909ae15dfd27

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_fa.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceChangeBaseVacuumHeisenbergCombinationStatement
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticePrescribedFinitelyManySplitPlacesStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_e3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDataDistinctPlacesCommuteStatement
import Definitions.hex_69.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OverAllExists
import Definitions.hex_b2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewise
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactMapsPair
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumChangeAtSplitPlacesProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_FinPl_AllCombProof_overAll_cons
import Theorems.hex_e8.hex_22.Thm_GlobalTheory_FinPl_AllCombProof_overAll_nil
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_FinPl_ValDbl_overAll_cons
import Theorems.hex_37.hex_a3.Thm_GlobalTheory_FinPl_ValDbl_overAll_nil
import Theorems.hex_e1.hex_5a.Thm_GlobalTheory_FinPl_ValDbl_overAll_vac
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_03.hex_05.Thm_GlobalTheory_T_splitPlaceData_distinct_places_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.RebaseProof
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ι : Type} {p : ι → SplitPt D k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {α : ∀ i, Frame (p i) S n'} {β : ∀ i, Frame (p i) T n}
variable {NS : Lat S} {NT : Lat T} {Ψ : ι → Matrix n n' k → ℂ}
namespace GlobalTheory.FinPl.RebaseProof
theorem _root_.solution (hstd : IsStdChar D ψ (-1)) (hunit : ∀ i, (p i).UnitAA) (hinj : Function.Injective fun i => (p i).v)
    (i : ι) (l : List ι) (hnd : l.Nodup) (hil : i ∉ l) (b : WO S T → ℂ)
    (hb : ∀ j ∈ l, Vac ψ S T NS NT (· = (p j).v) b) :
    ∀ f', (∃ k', Over ψ (α i) (β i) NS NT b (Ψ i) k' ∧ OverAll ψ α β NS NT Ψ l k' f') →
      ∃ h, OverAll ψ α β NS NT Ψ l b h ∧ Over ψ (α i) (β i) NS NT h (Ψ i) f' := by
  induction l with
  | nil =>
    rintro f' ⟨k', hk', hl⟩
    rw [ValDbl.overAll_nil.1 hl]
    exact ⟨b, ValDbl.overAll_nil.2 rfl, hk'⟩
  | cons j l ih =>
    rintro f' ⟨k', hk', hl⟩
    rw [List.nodup_cons] at hnd
    have hij : i ≠ j := fun e => hil (e ▸ List.mem_cons_self)
    have hil' : i ∉ l := fun h' => hil (List.mem_cons_of_mem _ h')
    obtain ⟨m, hm, hmO⟩ := ValDbl.overAll_cons.1 hl
    obtain ⟨h₀, hh₀, hO₀⟩ := ih hnd.2 hil' (fun j' hj' => hb j' (List.mem_cons_of_mem _ hj')) m ⟨k', hk', hm⟩
    have hv := ValDbl.overAll_vac hstd hinj l b h₀ hh₀ j hnd.1 (hb j List.mem_cons_self)
    obtain ⟨g', hg'1, hg'2⟩ := GlobalTheory.T.splitPlaceData_distinct_places_commute D k (p i) (p j) n n' n n' ψ hstd (hunit i) (hunit j)
      (fun e => hij (hinj e)) S T (α i) (β i) (α j) (β j) NS NT h₀ m f' (Ψ i) (Ψ j) hv hO₀ hmO
    exact ⟨g', ValDbl.overAll_cons.2 ⟨h₀, hh₀, hg'1⟩, hg'2⟩
end GlobalTheory.FinPl.RebaseProof
