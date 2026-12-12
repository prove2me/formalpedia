-- Prove2me | solution 1 for GlobalTheory.DefiniteRealZeta.real_zeta_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:51.317805+00:00
-- url     : https://prove2.me/submissions/3a3a3b44-67be-4031-99b3-08ab47b99c01

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodSecond
import Theorems.hex_b9.hex_96.Thm_GlobalTheory_DefiniteRealZeta_triple_fixed
import Theorems.hex_27.hex_59.Thm_GlobalTheory_DefiniteRealZeta_zetaOn_real
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_52.hex_fa.Thm_GlobalTheory_DefiniteLevel_eq_neg_one_of_hasSig
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open GlobalTheory GlobalTheory.DefiniteRealZeta
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DefiniteRealZeta
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → G.p = 0 → G.q = 0 →
    ∀ (X₂ : Spc F E (a' + a')) (i : UA σ G.V'.J × UA σ G.V'.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B G.V' X₂ i K₂ →
    ∀ [MeasurableSpace (Fin a' × Fin (a + a') → AF F)] [BorelSpace (Fin a' × Fin (a + a') → AF F)] (m : Measure (Fin a' × Fin (a + a') → AF F)), m.IsAddHaarMeasure →
    ∃ f ∈ G.M'.Pol B.ψ B.emb, f ≠ 0 ∧ ∀ φ : ∀ v : Pl F, (Fin a' × Fin (a + a') → Fv F v) → ℂ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → pure f φ ≠ 0 →
      ∀ μ : Measure (UAtSub σ G.V' (evI F)), μ.IsHaarMeasure → ∃ z : ℂ, z ≠ 0 ∧ ∀ s : ℂ, zetaOn m om' (pure f φ) i K₂ _ μ s = z := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT hp hq X₂ i K₂ hD _ _ m hm
  obtain ⟨f, hf, hf0, hfix⟩ := (triple_fixed hKP.base hT).2
  have hV := hT.geo.hV'
  refine ⟨f, hf, hf0, fun φ hφ hvac h0 μ hμ => zetaOn_real hT.base hV (fun w => Or.inr ?_) hT.geo.hM' hD m hm hfix φ hφ hvac
    h0 μ hμ⟩
  rw [hq] at hV
  exact GlobalTheory.DefiniteLevel.eq_neg_one_of_hasSig (hV.sig w) (hV.cartan w)
end GlobalTheory.DefiniteRealZeta
