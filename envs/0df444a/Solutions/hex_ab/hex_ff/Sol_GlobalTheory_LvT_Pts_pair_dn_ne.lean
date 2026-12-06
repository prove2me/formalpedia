-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.pair_dn_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:20.344773+00:00
-- url     : https://prove2.me/submissions/23a941d7-15c8-402f-8b15-f5e46aeae067

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_LvT_Pts_TAt_ne
import Theorems.hex_cd.hex_8b.Thm_GlobalTheory_LvT_Pts_pair_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution (h : TAt T ST) {d : Deco E n ST ∅} (hd : d.Ok) {P Q : ST} (hQ : Q ≠ P) {g : Sp E n → Res P.1}
    (hu : (d.dn P g).Ok) : pair (h.unif Q) _ hu = pair (h.unif Q) d hd :=
  pair_congr _ hu hd (((hd.dnN_spec P (h.ne P)).2.2.1 Q.1 (fun e => hQ (Subtype.ext e)) (h.st P Q)).localization_eq)
    (by classical exact Function.update_of_ne hQ _ _)
end GlobalTheory.LvT.Pts
