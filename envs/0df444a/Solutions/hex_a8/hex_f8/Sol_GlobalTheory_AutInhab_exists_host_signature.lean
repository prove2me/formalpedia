-- Prove2me | solution 1 for GlobalTheory.AutInhab.exists_host_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:32:17.430642+00:00
-- url     : https://prove2.me/submissions/289a61d1-bf92-4787-abb5-f6f0506eafd0

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisExtra
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InclEIntMem
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Theorems.hex_02.hex_c2.Thm_GlobalTheory_AutInhab_ofSignature_spec
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.AutInhab
namespace GlobalTheory.AutInhab
theorem _root_.solution (R : Formalism.BasicNotions.Ranks) (H : Formalism.BasicNotions.Host R) (p q : ℕ) :
    ∃ I : AutInst, @LiesOver I H.F H.E _ _ H.cmStar _ ∧ I.n = p + q ∧ ∀ v, I.pAt v = p ∧ I.qAt v = q :=
  letI := H.cmStar
  ⟨ofSignature (GlobalTheory.Mem.host_cmData R H) p q, ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    ofSignature_spec _ p q⟩
end GlobalTheory.AutInhab
