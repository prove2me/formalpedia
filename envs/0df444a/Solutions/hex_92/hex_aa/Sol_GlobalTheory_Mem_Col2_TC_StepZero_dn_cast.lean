-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.dn_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:38.020945+00:00
-- url     : https://prove2.me/submissions/118134d0-3c19-4ded-8da8-b95a5835a264

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_ba.hex_1e.Thm_GlobalTheory_Mem_Col2_TC_StepZero_redK_rfl
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution {d' d : DecoSet X.E n ST SG} (h : d' = d) (P : ST) (g : Module.Dual (Res P.1) (TDat.Red (d'.1.dnN P) P.1))
    (g' : Module.Dual (Res P.1) (TDat.Red (d.1.dnN P) P.1)) (hg : ∀ x, g x = g' (redK h P x)) :
    d'.dn P (TDat.extF _ P.1 g) = d.dn P (TDat.extF _ P.1 g') := by
  subst h
  obtain rfl : g = g' := LinearMap.ext fun x => (hg x).trans (by rw [redK_rfl])
  rfl
end GlobalTheory.Mem.Col2.TC.StepZero
