-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtLev.latQuot_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:53:54.713817+00:00
-- url     : https://prove2.me/submissions/f251f0c8-e2a1-40cc-b337-2096fa2f06a8

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_5d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapComp
import Definitions.hex_b6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjPiQuotPowKerEqStatement
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLaRingOfIntegersStatement
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
import Theorems.hex_b8.hex_78.Thm_GlobalTheory_UPel_HT_EtLev_mem_smul_top_iff_wSub
import Theorems.hex_2a.hex_8d.Thm_GlobalTheory_T_exists_surjective_pi_quotient_pow_ker_eq
import Theorems.hex_1e.hex_e7.Thm_GlobalTheory_UPel_HT_EtLev_projective_La_int
import Theorems.hex_2e.hex_c9.Thm_P2M_GlobalTheory_T_finrank_La_ringOfIntegers__28bfacbb2069


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.UPel.HT.EtLev
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (w0 : Ideal (𝓞 D.F)) (r : ℕ),
    w0.IsMaximal →
    ∃ g : D.La →+ (Fin (D.m * D.n) → 𝓞 D.F ⧸ w0 ^ r), Function.Surjective g ∧
      (∀ (c : 𝓞 D.F) (x : D.La), g (algebraMap (𝓞 D.F) D.O c • x) = Ideal.Quotient.mk (w0 ^ r) c • g x) ∧
      ∀ x, g x = 0 ↔ x ∈ GlobalTheory.UPel.HT.EtLev.wSub D w0 r := by
  intro p _ D w0 r hw
  letI iL : Module (𝓞 D.F) D.La := Module.compHom D.La (algebraMap (𝓞 D.F) D.O)
  haveI := projective_La_int D
  haveI := D.finLa
  haveI : Module.Finite (𝓞 D.F) D.La := Module.Finite.of_restrictScalars_finite ℤ (𝓞 D.F) D.La
  obtain ⟨g, hs, hk⟩ := GlobalTheory.T.exists_surjective_pi_quotient_pow_ker_eq w0 hw r _ (GlobalTheory.T.finrank_La_ringOfIntegers' D)
  refine ⟨g.toAddMonoidHom, hs, fun c x => ?_, fun x => ?_⟩
  · show g (c • x) = _
    rw [map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    rfl
  · show g x = 0 ↔ _
    rw [hk]
    exact mem_smul_top_iff_wSub D w0 r x
end GlobalTheory.UPel.HT.EtLev
