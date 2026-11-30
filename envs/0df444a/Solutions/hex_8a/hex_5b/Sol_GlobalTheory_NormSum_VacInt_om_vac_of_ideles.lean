-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.om_vac_of_ideles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:20.052297+00:00
-- url     : https://prove2.me/submissions/1e643598-26c1-462e-9a47-ec81c20b27a8

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_c8.hex_9e.Thm_GlobalTheory_NormSum_VacInt_part_mul_compl
import Theorems.hex_79.hex_d8.Thm_GlobalTheory_NormSum_VacInt_intG_part
import Theorems.hex_d9.hex_19.Thm_GlobalTheory_NormSum_VacInt_suppSplit_part
import Theorems.hex_52.hex_e7.Thm_GlobalTheory_NormSum_VacInt_suppInert_part
import Theorems.hex_be.hex_e9.Thm_GlobalTheory_NormSum_VacInt_moves_std
import Theorems.hex_52.hex_a5.Thm_GlobalTheory_NormSum_VacInt_iop_self
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
    (hk' : IntG D (k' : GL (Fin d) (AE D))) (x x' : (AE D)ˣ)
    (h2 : ∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x : AE D) - 1))
    (h2' : ∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x' : AE D) - 1))
    (h3 : x = Matrix.GeneralLinearGroup.det (part D (fun q => ¬ InertQ D q) k : GL (Fin a) (AE D)) * sgU D x)
    (h3' : x' = Matrix.GeneralLinearGroup.det (part D (fun q => ¬ InertQ D q) k' : GL (Fin d) (AE D)) * sgU D x') :
    W.Om k k' e0 = ((W.chV.f x' ^ W.ep * W.chV'.f x ^ W.ep' : ℂˣ) : ℂ) • e0 := by
  conv_lhs => rw [← part_mul_compl D (fun q => ¬ InertQ D q) k, ← part_mul_compl D (fun q => ¬ InertQ D q) k']
  rw [W.mul _ _ _ _ _ hT, W.inert _ _ (intG_part D _ hk) (intG_part D _ hk') (suppInert_part D k) (suppInert_part D k'),
    W.split _ _ x x' _ _ (suppSplit_part D k) (suppSplit_part D k') (fun q hq h => ⟨h2 q hq h, h2' q hq h⟩) h3 h3'
      (moves_std D (intG_part D _ hk)) (moves_std D (intG_part D _ hk'))]
  rw [La0, iop_self D _ _ he]
  rfl
end GlobalTheory.NormSum.VacInt
