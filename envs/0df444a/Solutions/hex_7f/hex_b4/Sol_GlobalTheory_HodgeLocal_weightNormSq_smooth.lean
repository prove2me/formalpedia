-- Prove2me | solution 1 for GlobalTheory.HodgeLocal.weightNormSq_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:52.076083+00:00
-- url     : https://prove2.me/submissions/e8ecde9b-c3f6-4fd4-a83d-6c5af3119331

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExponentsGeneratingDivisorAtPointStatement
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratorDominantRoot
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_cb.hex_ae.Thm_GlobalTheory_ChernWeight_lineGram_pos
import Theorems.hex_90.hex_e4.Thm_GlobalTheory_ChernWeight_lineGram_smooth
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.AnForm.M GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam
open Filter Topology
open GlobalTheory GlobalTheory.HodgeLocal
open scoped ComplexOrder
namespace GlobalTheory.HodgeLocal
theorem _root_.solution (n : ℕ) (ι : Type) [Fintype ι] (m : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin m) (Fin m) ℂ) (Y : Set (Fin n → ℂ)) (π : (Fin n → ℂ) → ι → ℂ)
    (A : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℝ) (y : Fin n → ℂ)
    (hH : GlobalTheory.HermFrame.IsPosFrame U H) (hA : GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsFlagFamily Y U π A) (hy : y ∈ Y) :
    ContDiffAt ℝ 2 (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.weightNormSq H π A lam) y ∧ 0 < GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.weightNormSq H π A lam y := by
  have hp := fun i => GlobalTheory.ChernWeight.lineGram_pos hH hA hy i
  have hfs := GlobalTheory.ChernWeight.lineGram_smooth hH hA hy
  refine ⟨?_, Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp i).1 _⟩
  show ContDiffAt ℝ 2 (fun x => ∏ i, (GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.lineGram H π A i x () ()).re ^ (-lam i)) y
  exact contDiffAt_prod fun i _ => (hfs i).rpow_const_of_ne (hp i).1.ne'
end GlobalTheory.HodgeLocal
