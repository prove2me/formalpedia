-- Prove2me | solution 1 for GlobalTheory.SplitIndex.split_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:06:47.806029+00:00
-- url     : https://prove2.me/submissions/66401673-da39-4185-885a-ad80c60e10d3

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeNotDvdRelIndexSplitPlace
import Theorems.hex_59.hex_2c.Thm_GlobalTheory_SplitIndex_finPart_cA_eq_zero
import Theorems.hex_4e.hex_05.Thm_GlobalTheory_SplitIndex_map_add_nsmul
import Theorems.hex_cd.hex_42.Thm_GlobalTheory_SplitIndex_approx
import Theorems.hex_fb.hex_14.Thm_GlobalTheory_SplitIndex_core_split
import Theorems.hex_d8.hex_2f.Thm_GlobalTheory_SplitIndex_mem_of_inert
import Theorems.hex_24.hex_23.Thm_GlobalTheory_SplitIndex_mul_splitIdem_eq_zero
import Theorems.hex_0d.hex_00.Thm_GlobalTheory_SplitIndex_finPart_incA_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_FinWeil_coe_sgO
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitIndex
open GlobalTheory.SplitScalar
variable {D : D7}
namespace GlobalTheory.SplitIndex
theorem _root_.solution {S T : HSp D} {e : AE D} (he : IsSplitIdem D e) {Λ : AddSubgroup (WO S T)}
    (hΛ : ∀ a : AE D, finPart D a ∈ intAE D → ∀ u ∈ Λ, a • u ∈ Λ) {q : ℕ} (hq : q.Prime)
    (hin : Formalism.MainNotions.StandardLatticesGL3.InertQ D q) {x : WO S T} (hx : q • x ∈ Λ) : e • x ∈ Λ := by
  have heI : finPart D e ∈ intAE D :=
    GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, he.1])
  obtain ⟨r, s, hs, hs', hz⟩ := approx hq.pos heI
  have h0 : finPart D (e - (incA D (r : D.host.E) + q • s)) = 0 := by rw [RingHom.map_sub, ← hz, sub_self]
  have h0' := finPart_cA_eq_zero h0
  rw [RingHom.map_sub, map_add_nsmul, GlobalTheory.DualPairCheck.cA_incA, GlobalTheory.SplitIdem.star_eq_conj,
    ← GlobalTheory.FinWeil.coe_sgO] at h0'
  exact core_split ((incA D).comp (algebraMap (𝓞 D.host.E) D.host.E)) Λ (fun a => finPart D a ∈ intAE D) hΛ
    finPart_incA_mem q x hx e (cA D e) s (cA D s) heI hs hs' he.1 he.2.1 r (GlobalTheory.FinWeil.sgO D r)
    (mul_splitIdem_eq_zero he h0) (mul_splitIdem_eq_zero he h0') (mem_of_inert hq hin r)
end GlobalTheory.SplitIndex
