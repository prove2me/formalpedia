-- Prove2me | solution 1 for UpperTheory.V.TC.hasSat_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:06:34.414146+00:00
-- url     : https://prove2.me/submissions/f95bb876-9b28-4b23-a2c0-9c162b42c5de

import Mathlib
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_a3.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDualC
import Theorems.hex_8c.hex_1c.Thm_UpperTheory_V_TC_hasSatGL_dual
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory.ContraPair (barK invTOp Paired)
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TC
open InvT
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (π : CuspSub E a)
variable {π} {π' : CuspSub E a}
namespace UpperTheory.V.TC
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} {B : Multiset ℂˣ} (h : (CG.mk π).HasSat w B) :
    (CG.mk (dual π)).HasSat w (B.map (·⁻¹)) := hasSatGL_dual h
end UpperTheory.V.TC
