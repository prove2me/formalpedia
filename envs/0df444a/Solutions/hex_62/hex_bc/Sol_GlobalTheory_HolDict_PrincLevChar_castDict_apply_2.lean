-- Prove2me | solution 2 for GlobalTheory.HolDict.PrincLevChar.castDict_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:36.372277+00:00
-- url     : https://prove2.me/submissions/e45e0020-439b-4164-9e07-e898d711c4fa

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_ae.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryCharacterTrivialOnPrincipalLevelStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationPrincipalLevelEqCoreLevelOpenStatement
import Definitions.hex_ba.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryCharEqOneOnPrincipalLevel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.PrincLevChar
namespace GlobalTheory.HolDict.PrincLevChar
theorem _root_.solution {D : D7} {Y : Type} {V W : HSp D} (hV : V = W) (μ : GA D V → Y) (k : GA D W) :
    castDict hV μ k = μ (cast (congrArg (GA D) hV.symm) k) := by
  subst hV
  rfl
end GlobalTheory.HolDict.PrincLevChar
