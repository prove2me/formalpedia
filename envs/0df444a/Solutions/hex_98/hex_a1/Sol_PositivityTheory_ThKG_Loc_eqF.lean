-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.eqF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:37.438561+00:00
-- url     : https://prove2.me/submissions/1f01cd64-7aab-468e-99a1-1bf5b62ceb7f

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Theorems.hex_a8.hex_06.Thm_PositivityTheory_ThKG_Loc_admitted_upd
import Theorems.hex_6c.hex_2c.Thm_P2M_PositivityTheory_ThKG_Loc_I_right__a7a14bc25df2
import Theorems.hex_df.hex_6d.Thm_PositivityTheory_ThKG_Loc_Side_act
import Theorems.hex_2c.hex_90.Thm_PositivityTheory_ThKG_Loc_Side_linF
import Theorems.hex_71.hex_fe.Thm_PositivityTheory_ThKG_Loc_exists_test_vectors_at_place
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b9.hex_27.Thm_PositivityTheory_ThKG_I_smul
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
theorem _root_.solution (s : Side B M om pi p S) (s₁ : Side B M₁ om₁ pi₁ p₁ S₁) (b : Br B M om M₁ om₁ H' χ r S S₁ Ev L Λ)
    (j : Inj B M₁ om₁ pi₁ p₁ S₁) (pt : Pt B M S pi₁ p₁ L Λ) (v : Pl F) {t h₁ m u} (hl : IsLevi H' t h₁ m) (hu : u ∈ unip σ W H')
    (h₁v : h₁ ∈ UAt σ W₁ (evFin F v)) {x x' y y'} (hx : x ∈ S v) (hx' : x' ∈ S v) (hy : y ∈ SB _) (hy' : y' ∈ SB _)
    (a : Acts (evFin F v) (om (1, u * m)) x x') (a₁ : Acts (evFin F v) (om₁ (1, h₁)) y y') (e : p₁ v (Λ v x) = p₁ v y) :
    p₁ v (Λ v x') = sc χ r t • p₁ v y' := by
  obtain ⟨f, hf, φ, ψ, c, hc, hφ, hψ, h1, h2⟩ := exists_test_vectors_at_place b j pt v
  obtain ⟨z, hz, az⟩ := s₁.stab v h₁ h₁v _ (b.mapS v x hx)
  have := h2 (Λ v x' + (-sc χ r t) • z) (add_mem (b.mapS v _ hx') (Submodule.smul_mem _ _ hz)) (funext fun g => by
    have k := b.rule f hf _ (hφ.upd hx) t h₁ m hl u hu g
    rw [s.act hφ f hx a, h1 _ hx', h1 _ hx, I_smul, I_smul, ← I_right', s₁.act hψ _ (b.mapS v x hx) az] at k
    rw [s₁.linF hψ _ (b.mapS v _ hx') hz, Pi.zero_apply]
    apply mul_left_cancel₀ hc
    rw [mul_add, k]; ring)
  rw [map_add, map_smul, neg_smul, add_neg_eq_zero] at this
  rw [this, s₁.wdF v h₁ h₁v _ (s₁.le v (b.mapS v x hx)) _ hy _ (s₁.le v hz) _ hy' az a₁ e]
end PositivityTheory.ThKG.Loc
