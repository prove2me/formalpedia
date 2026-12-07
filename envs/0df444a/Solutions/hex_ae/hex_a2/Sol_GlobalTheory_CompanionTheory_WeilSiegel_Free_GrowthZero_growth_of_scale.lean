-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero.growth_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:27:26.994795+00:00
-- url     : https://prove2.me/submissions/3de0771b-0ec8-4f0d-856c-0ddf01aafd0b

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneProductStatement
import Definitions.hex_1d.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandardStatement
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Definitions.hex_e6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneEuler
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_AbsTprod_abs_tprod
import Theorems.hex_f4.hex_e4.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_exponents
import Theorems.hex_12.hex_87.Thm_GlobalTheory_CompanionTheory_SW_Growth_exists_pos_mass
import Theorems.hex_51.hex_71.Thm_GlobalTheory_LFun_Converges_multipliable
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero
open GlobalTheory.CompanionTheory.SW.Growth
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d M : ℕ}
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero
theorem _root_.solution (b : Module.Basis (Fin d) F E)
    (μ : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E))
    (hscale : ∀ (v : HeightOneSpectrum (𝓞 F)) (a e : ℕ), 0 < a → Ideal.span {(a : 𝓞 F)} ≤ v.asIdeal ^ e →
      ¬ Ideal.span {(a : 𝓞 F)} ≤ v.asIdeal ^ (e + 1) →
      μ v (dilSet b v a) = ENNReal.ofReal ((Ideal.absNorm v.asIdeal : ℝ) ^ (e * (2 * M - 2))) * μ v (latV b v))
    (hfin : ∀ v, μ v (latV b v) < ⊤)
    (hsum : Summable fun v => |(μ v (latV b v)).toReal - 1|)
    (hne : ∀ v, μ v ≠ 0) :
    (∀ a : ℕ, 0 < a → ∀ v, μ v (dilSet b v a) < ⊤) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ k : ℕ, ∃ a : ℕ, k < a ∧
        κ * (a : ℝ) ^ (Module.finrank ℚ F * (2 * M - 2)) ≤ ∏' v, (μ v (dilSet b v a)).toReal := by
  have hdil : ∀ (a : ℕ), 0 < a → ∀ v, μ v (dilSet b v a) < ⊤ := by
    intro a ha v
    obtain ⟨e, he, -, -⟩ := exists_exponents (F := F) a ha
    rw [hscale v a (e v) ha (he v).1 (he v).2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin v)
  have hpos : ∀ v, 0 < (μ v (latV b v)).toReal := by
    intro v
    obtain ⟨n, hn, hnz⟩ := exists_pos_mass b v (μ v) (hne v)
    obtain ⟨e, he, -, -⟩ := exists_exponents (F := F) n hn
    have hz : μ v (latV b v) ≠ 0 := by
      intro h0
      rw [hscale v n (e v) hn (he v).1 (he v).2, h0, mul_zero] at hnz
      exact hnz rfl
    exact ENNReal.toReal_pos hz (hfin v).ne
  obtain ⟨hmulL, -, hprodpos, -⟩ := GlobalTheory.CompanionTheory.SW.AbsTprod.abs_tprod _ (fun v => (μ v (latV b v)).toReal) hsum
  refine ⟨hdil, ∏' v, (μ v (latV b v)).toReal, hprodpos hpos, fun k => ⟨k + 1, Nat.lt_succ_self k, ?_⟩⟩
  set a := k + 1 with hadef
  have ha : 0 < a := Nat.succ_pos k
  obtain ⟨e, he, hfs, hprod⟩ := exists_exponents (F := F) a ha
  have hid : ∀ v, (μ v (dilSet b v a)).toReal =
      (((Ideal.absNorm v.asIdeal : ℝ)) ^ e v) ^ (2 * M - 2) * (μ v (latV b v)).toReal := by
    intro v
    rw [hscale v a (e v) ha (he v).1 (he v).2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), pow_mul]
  have hf2 : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) => (((Ideal.absNorm v.asIdeal : ℝ)) ^ e v) ^ (2 * M - 2)) :=
    hfs.fun_comp (g := fun y : ℝ => y ^ (2 * M - 2)) (one_pow _)
  have hmul : Multipliable
      (fun v : HeightOneSpectrum (𝓞 F) => (((Ideal.absNorm v.asIdeal : ℝ)) ^ e v) ^ (2 * M - 2)) :=
    (hasProd_prod_of_ne_finset_one (s := Set.Finite.toFinset hf2) (fun v hv =>
      by_contra fun h => hv ((Set.Finite.mem_toFinset hf2).2 h))).multipliable
  rw [tprod_congr hid, hmul.tprod_mul hmulL, tprod_eq_finprod hf2, ← finprod_pow hfs, hprod, ← pow_mul,
    mul_comm]
end GlobalTheory.CompanionTheory.WeilSiegel.Free.GrowthZero
