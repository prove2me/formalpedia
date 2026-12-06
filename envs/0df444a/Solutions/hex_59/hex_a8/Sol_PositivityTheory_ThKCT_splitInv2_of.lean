-- Prove2me | solution 1 for PositivityTheory.ThKCT.splitInv2_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:18:51.060701+00:00
-- url     : https://prove2.me/submissions/47c3f359-3b58-461d-9847-8ea5db7a2630

import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_f0.hex_b4.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitInv
import Theorems.hex_84.hex_3d.Thm_PositivityTheory_ThKCT_I_rat
import Theorems.hex_f4.hex_6d.Thm_PositivityTheory_ThKCT_law_ne
import Theorems.hex_78.hex_82.Thm_PositivityTheory_ThKCT_split_uniq
import Theorems.hex_6f.hex_3e.Thm_PositivityTheory_ThKF_L2_integral_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (hU : UnipEx) (hS : StabDec) (hT : ThetaBasic) (hP : TriplePair) (hG : GrpTop) (hE : EpsOf) :
    PositivityTheory.ThKG.Loc.SplitInv2 := by
  intro F E _ _ _ _ _ σ B a a' G X om om' h3 d₁ W₁ H' i₀ i₁ hH f hf fa fb hs
  obtain ⟨p1, p2, -⟩ := hP F E σ B a a' G X om om' h3
  have hinv : ∀ γ ∈ ratU σ G.W.J, ∀ h, f (γ * h) = f h := by
    rcases hf with ⟨Φ, hΦ, rfl⟩ | ⟨Φ, hΦ, -, rfl⟩
    exacts [I_rat hT p1 hΦ, I_rat hT p2 hΦ]
  refine ⟨?_, fun h0 => split_uniq hU h3 hH hs ⟨fun μ 𝓕 _ _ _ h => by simp [h0], fun t m _ h => by simp, fun t m _ h => by simp⟩⟩
  obtain ⟨⟨ν, 𝓕, a1, a2, a3⟩, -, -, a4, ⟨lev, -, hl, -⟩, -, t, ht⟩ :=
    hU F E σ B _ _ G.W W₁ H' i₀ i₁ _ _ h3.base (Or.inr h3.geo.hW) hH
  obtain ⟨-, -, hn⟩ := hS F E σ B _ _ G.W W₁ H' i₀ i₁ _ _ h3.base (Or.inr h3.geo.hW) hH
  obtain ⟨-, -, -, b4, -⟩ := hG F E σ h3.base.cm _ G.W.J (hE F E σ B h3.base _ G.W _ _ (Or.inr h3.geo.hW)).1
  have : BorelSpace (UA σ G.W.J) := ⟨rfl⟩
  have : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  have : IsTopologicalGroup (UA σ G.W.J) := Subgroup.instIsTopologicalGroupSubtypeMem _
  have : IsTopologicalGroup (unip σ G.W H') := Subgroup.instIsTopologicalGroupSubtypeMem _
  have : BorelSpace (unip σ G.W H') := Subtype.borelSpace _
  have := a4 ν a1
  have : Countable ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) :=
    Function.Injective.countable (f := fun x => (⟨x.1.1, x.2⟩ : ratU σ G.W.J)) fun x y e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ratU σ G.W.J => z.1) e))
  have hc : ∀ u ∈ unip σ G.W H', ∀ h, fa (u * h) + fb (u * h) = fa h + fb h := fun u hu h => by
    have e1 := hs.1 ν 𝓕 a1 a2 a3 (u * h)
    have e2 := hs.1 ν 𝓕 a1 a2 a3 h
    rw [Pi.add_apply] at e1 e2
    rw [e1, e2, ← PositivityTheory.ThKF.L2.integral_right a2 (fun v => f (v.1 * h))
      (fun γ hγ x => by rw [Subgroup.coe_mul, mul_assoc]; exact hinv γ.1 hγ _) ⟨u, hu⟩]
    simp only [Subgroup.coe_mul, mul_assoc]
  intro u hu h
  have hu' := hn _ _ _ (hl t⁻¹ 1) u hu
  have e : lev (t⁻¹, 1) = (lev (t, 1))⁻¹ := by rw [← map_inv, Prod.inv_mk, inv_one]
  have s1 := hc _ hu' (lev (t, 1) * h)
  rw [e, inv_inv, mul_assoc, inv_mul_cancel_left, mul_assoc, hs.2.1 t _ (hl t 1), hs.2.1 t _ (hl t 1), hs.2.2 t _ (hl t 1),
    hs.2.2 t _ (hl t 1)] at s1
  have s0 := hc u hu h
  have hne := law_ne X.α X.β ht (show (a' : ℝ) / 2 < (a : ℝ) / 2 by
    have : (a' : ℝ) < a := by exact_mod_cast h3.geo.lt
    linarith)
  have k : fa (u * h) = fa h := by
    refine sub_eq_zero.1 (mul_left_cancel₀ (sub_ne_zero.2 hne) ?_)
    linear_combination s1 - (X.β t : ℂ) * (((absE F E t : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) * s0
  exact ⟨k, by linear_combination s0 - k⟩
