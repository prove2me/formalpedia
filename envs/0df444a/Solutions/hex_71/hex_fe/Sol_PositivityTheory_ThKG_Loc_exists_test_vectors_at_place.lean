-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.exists_test_vectors_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:33.184489+00:00
-- url     : https://prove2.me/submissions/6804f3b5-4600-412e-9f64-7c80dcb628b5

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Theorems.hex_a8.hex_06.Thm_PositivityTheory_ThKG_Loc_admitted_upd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {B : Base F E} {M : Model σ X W} {om : Rep σ X W} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)}
variable {M₁ : Model σ X₁ W₁} {om₁ : Rep σ X₁ W₁} {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type}
  [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)] {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}
  {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (b : Br B M om M₁ om₁ H' χ r S S₁ Ev L Λ) (j : Inj B M₁ om₁ pi₁ p₁ S₁) (pt : Pt B M S pi₁ p₁ L Λ) (v : Pl F) :
    ∃ f ∈ M.Pol B.ψ B.emb, ∃ φ ψ, ∃ c : ℂ, c ≠ 0 ∧ admitted M S φ ∧ admitted M₁ S₁ ψ ∧
      (∀ x ∈ S v, Ev (pure f (Function.update φ v x)) = c • pure (L f) (Function.update ψ v (Λ v x))) ∧
      ∀ y ∈ S₁ v, M₁.I om₁ (pure (L f) (Function.update ψ v y)) = 0 → p₁ v y = 0 := by
  obtain ⟨f, hf, φ, hφ, h1, h2⟩ := pt
  obtain ⟨c, ψ, hc, hψ, h3, h4⟩ := b.fac φ hφ v
  refine ⟨f, hf, φ, ψ, c, hc, hφ, hψ, h4 f, fun y hy h0 => by_contra fun hn => j _ (b.pol f hf) _ (hψ.upd hy) h1 (fun u => ?_) h0⟩
  by_cases e : u = v
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]
    obtain ⟨a, ha⟩ := h3 u
    intro z
    exact h2 u (by rw [ha, map_smul, z, smul_zero])
end PositivityTheory.ThKG.Loc
