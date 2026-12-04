-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KostL.deg_frC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:16:17.118537+00:00
-- url     : https://prove2.me/submissions/b39012c7-0939-498d-8854-7699a7184f8f

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfMapEq
import Definitions.hex_b2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanishingKernelLeviReal
import Theorems.hex_e5.hex_f2.Thm_GlobalTheory_CompanionTheory_KostL_card_parts
import Theorems.hex_c4.hex_ed.Thm_GlobalTheory_CompanionTheory_KostL_frC_apply
import Theorems.hex_69.hex_50.Thm_GlobalTheory_CompanionTheory_KostL_part_frC
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KostL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.RealMult.Kost
open CompanionTheory.D.LK (Pos Cn Sup Wt bd lift allT Ft InN ev evK evd Ref key sg ann cre cpt wt om)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open Formalism.REAL (GlRel KHighest IsWeight etr)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.KostL
theorem _root_.solution {B : Finset (Lt n)} {j : ℕ} {y : Cn n V} (hy : Sup (allT n) ∅ j y) : DegL (j + B.card) (frC B y) := by
  intro S h
  have h1 : ppart S = B := part_frC B y S h
  rw [frC_apply, if_pos h1] at h
  have h2 := (hy _ h).2
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)] at h2
  rw [card_parts S, h2, h1]
end GlobalTheory.CompanionTheory.KostL
