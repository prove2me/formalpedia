-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.om_vac_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:51.552674+00:00
-- url     : https://prove2.me/submissions/9f45882a-6ca1-45d0-aeb0-c54232e3dae9

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_6d.hex_bf.Thm_GlobalTheory_NormSum_VacInt_exists_idele
import Theorems.hex_8a.hex_5b.Thm_GlobalTheory_NormSum_VacInt_om_vac_of_ideles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
open Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a d : ℕ} {e0 : VC D a d → ℂ}
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (he : e0 ∈ Th D (tor0 D cc δ) (stdL D a) (stdL D d)) (hT : e0 ∈ TT D (tor0 D cc δ) a d)
    (W : WeilO D cc δ a d e0) {k : GA D a} {k' : GA D d} (hk : IntG D (k : GL (Fin a) (AE D)))
    (hk' : IntG D (k' : GL (Fin d) (AE D))) :
    ∃ x x' : (AE D)ˣ, IntU D x ∧ IntU D x' ∧
      W.Om k k' e0 = ((W.chV.f x' ^ W.ep * W.chV'.f x ^ W.ep' : ℂˣ) : ℂ) • e0 := by
  obtain ⟨x, h1, h2, h3⟩ := exists_idele D hk
  obtain ⟨x', h1', h2', h3'⟩ := exists_idele D hk'
  exact ⟨x, x', h1, h1', om_vac_of_ideles he hT W hk hk' x x' h2 h2' h3 h3'⟩
end GlobalTheory.NormSum.VacInt
