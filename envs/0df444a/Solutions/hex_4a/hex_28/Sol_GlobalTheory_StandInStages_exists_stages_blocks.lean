-- Prove2me | solution 1 for GlobalTheory.StandInStages.exists_stages_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:43:36.256687+00:00
-- url     : https://prove2.me/submissions/cb0809b5-9d17-48a9-85dd-766e9d8af0d1

import Mathlib
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsStagesWithDelta
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_Mem_DivInhab_exists_divStage
import Theorems.hex_b1.hex_48.Thm_GlobalTheory_Mem_GJInhab_inhabited_stage
import Theorems.hex_23.hex_90.Thm_GlobalTheory_Mem_GaloisStage_exists_nStage_adapt
import Theorems.hex_07.hex_69.Thm_GlobalTheory_Mem_SStageInhab_exists_sStage
import Theorems.hex_8f.hex_b1.Thm_GlobalTheory_Mem_StagesInhab_exists_rows
import Theorems.hex_f6.hex_46.Thm_GlobalTheory_Mem_StagesInhab_ipC_conj
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_Mem_StagesInhab_ipC_pos
import Theorems.hex_26.hex_26.Thm_GlobalTheory_Mem_locStage_inhabited
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.EX GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.StandInStages
namespace GlobalTheory.StandInStages
theorem _root_.solution (B : Base) (Del : ℚ) (letter : B.Word → Fin (B.R.k - 2) → Bool) (η : ℝ) (D : ℕ)
    (hD : 0 < Del) (hinj : Function.Injective letter)
    (gap : ∀ w τ (l : ℕ) (h : l + 1 < B.R.k - 1),
      (B.hcW w τ).v ⟨l, by omega⟩ - (B.hcW w τ).v ⟨l + 1, h⟩ = 4 * Del)
    (hu : ∀ w τ (l : ℕ) (h : l < B.R.k - 2), (B.hcW w τ).u ⟨l + 1, by omega⟩ =
      (B.hcW w τ).v ⟨l, by omega⟩ - 1 / 2 - (if letter w ⟨l, h⟩ then Del else 0))
    (kb : ∀ j, Tau B.R → Fin (B.R.sigW j).1 → ℤ) (ks : ∀ j, Tau B.R → Fin (B.R.sigW j).2 → ℤ) :
    ∃ (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (_ : NStage B C W)
      (G : GJStage B C), S.s.Del = Del ∧ S.s.letter = letter ∧ V.div.etaF = η ∧ W.kaBig = kb ∧ W.kaSmall = ks ∧
      (∀ μ j w, W.Ij μ j w = 0) ∧ (∀ μ j w, W.jw μ j w = 0) ∧ W.Drows = D ∧ W.Dall = D ∧
      (∀ u, Nontrivial (W.Mu u)) ∧ (∀ u i, Nonempty ((C.mem u).C.cls i)) ∧ Nonempty G.jet.Sit := by
  obtain ⟨W₀, h1, h2, h3⟩ := StagesInhab.exists_rows B D
  let W := reweight W₀ kb ks
  have hc : ∀ u i, Nonempty (((ColsModel.cols B).mem u).C.cls i) :=
    fun u _ => ⟨(1 : Tau B.R → (ZMod (B.T u))ˣ)⟩
  obtain ⟨L⟩ := locStage_inhabited
  obtain ⟨N, -⟩ := GaloisStage.exists_nStage_adapt B _ W L
  obtain ⟨V, -⟩ := DivInhab.exists_divStage B _ (GaloisStage.adapt W)
  obtain ⟨S, hS, hl, -⟩ := SStageInhab.exists_sStage B _ (GaloisStage.adapt W) Del hD gap letter hinj hu
    (fun u x _ y _ => (StagesInhab.ipC_conj B u y x).symm) (fun u x _ h => StagesInhab.ipC_pos B u x h)
    (show W₀.Drows ≤ W₀.Dall by omega)
  obtain ⟨G, -, hG⟩ := (GJInhab.inhabited_stage B (ColsModel.cols B)).2.2 (hc _ _) (hc _ _)
  exact ⟨_, GaloisStage.adapt W, retol V η, S, N, G, hS, hl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    h1, h2, h3, hc, hG⟩
end GlobalTheory.StandInStages
