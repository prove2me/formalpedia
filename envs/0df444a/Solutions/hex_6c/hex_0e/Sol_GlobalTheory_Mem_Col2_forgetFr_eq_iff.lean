-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.forgetFr_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:39:11.802565+00:00
-- url     : https://prove2.me/submissions/e71b892c-aa53-4660-9a1f-d7ae9e210670

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_Mem_Col2_forgetFr_res
import Theorems.hex_84.hex_d2.Thm_GlobalTheory_Mem_Col2_forgetFr_smul
import Theorems.hex_2b.hex_eb.Thm_GlobalTheory_Mem_Col2_redGQ_eq_one
import Theorems.hex_b6.hex_92.Thm_GlobalTheory_Mem_Col2_exists_of_forgetFr_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hd : Disjoint SG Q) (p q : DecoF E n ST SG Q) :
    forgetFr p = forgetFr q ↔ ∃ c : GLQ E n Q, (∀ P : Q, redGL n P.1 (c P) = 1) ∧
      q = ((1, 1, c) : UF E n × GLG E n SG × GLQ E n Q) • p := by
  constructor
  · intro h
    choose c hc1 hc2 using exists_of_forgetFr_eq hd h
    refine ⟨c, hc1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have e : q.deco = p.deco := by rw [← forgetFr_res q, ← h, forgetFr_res]
      exact e.trans (one_smul (UF E n × GLG E n SG) p.deco).symm
    · funext P
      show q.fr P = (1 : Sp E n ≃ₗ[E] Sp E n) * p.fr P * ((c P).1)⁻¹
      rw [hc2 P, one_mul, mul_inv_cancel_right]
  · rintro ⟨c, hc, rfl⟩
    rw [forgetFr_smul]
    show _ = ((1 : UF E n), redGQ E n SG Q (1, c)) • forgetFr p
    rw [redGQ_eq_one hc]
    exact (one_smul (UF E n × GLG E n (uSG SG Q)) _).symm
end GlobalTheory.Mem.Col2
