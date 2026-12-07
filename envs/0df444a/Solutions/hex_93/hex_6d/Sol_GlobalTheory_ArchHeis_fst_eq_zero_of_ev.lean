-- Prove2me | solution 1 for GlobalTheory.ArchHeis.fst_eq_zero_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:31.064507+00:00
-- url     : https://prove2.me/submissions/10544773-8914-477c-89ca-aed5c667dc35

import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanWeilOperatorIntertwinesSchroedinger

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchHeis
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ArchHeis
theorem _root_.solution {a : AF F} (h : evI F a = 0) : a.1 = 0 :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.mp h
end GlobalTheory.ArchHeis
