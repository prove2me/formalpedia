-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.killR_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:07:12.772423+00:00
-- url     : https://prove2.me/submissions/2cb68b97-b7ae-488d-b7a0-f14e94b64ea0

import Definitions.hex_97.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LamPS
import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
import Theorems.hex_d1.hex_ef.Thm_Formalism_MainNotions_N_Ln34_YA_split
import Theorems.hex_ae.hex_17.Thm_Formalism_MainNotions_N_Ln34_YA_mono
import Theorems.hex_c4.hex_80.Thm_Formalism_MainNotions_N_Ln34_annihilation_of_scaled_spans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
set_option maxHeartbeats 2000000
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (hd : dvdR) (hq : quotR D) (hn : normR D)
    (h9 : p9R D HW) (hS : splitR D HW) (hU : univR D HW) : killR D := by
  classical
  unfold killR
  intro l _ hl K LL hG
  unfold killA
  intro T₁ T₂ F r S η m h up b hA
  have hjmp : ∀ τ (X : Set ℤ), JumpsInV ((D.loc l).PD K) T₁.ρ τ X → JumpsInV ((D.loc l).PD K) T₂.ρ τ X :=
    hq l hl K LL hG T₁ T₂ F hA.1 hA.2.1 hA.2.2.1
  obtain ⟨η₁, h', b', hη, hh', hN⟩ := hn l hl K LL hG T₁ T₂ F r S η m h up b hA hjmp
  have hc2 := hN.2.1
  have hj2 := hN.2.2.2.2.1
  have hηb := hN.2.2.2.2.2.1
  have hbS := hN.2.2.2.2.2.2.1
  have hh1 := hN.2.2.2.2.2.2.2.1
  obtain ⟨π', E, h9'⟩ := h9 l hl K LL hG T₂ hc2
  have hjmp2 : ∀ τ, JumpsInV ((D.loc l).PD K) T₂.ρ τ (Set.Icc (-(h' : ℤ)) h') := by
    intro τ a ha
    have hmem := hj2 τ a ha
    have h1 := hηb τ
    have h2 := hbS τ
    rcases hmem with hmem | hmem
    · unfold deep at hmem
      split_ifs at hmem
      · obtain ⟨x1, x2⟩ := hmem
        constructor <;> omega
      · obtain ⟨x1, x2⟩ := hmem
        constructor <;> omega
    · obtain ⟨x1, x2⟩ := hmem
      constructor <;> omega
  have hSp := hS l hl K LL hG π' E h9' T₂ h' hh1 hc2 hjmp2
  choose s₀ hs₀card hs₀sub hs₀J using fun c => hU l hl K LL hG π' E h9' T₁ T₂ F S η₁ m h' up b' hN c
  have hB : latticeCoboundaries T₂.L ≤ F.ImF ((D.loc l).PD K) := by
    unfold LatHom.ImF
    exact le_sup_right
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : NeZero (finrank ℚ_[l] ↥(K0 K)) := by
    first
    | infer_instance
    | exact ⟨Module.finrank_pos.ne'⟩
    | exact ⟨(Formalism.MainNotions.N.Ln34.max_unramified_finrank_pos K).ne'⟩
    | exact ⟨(Formalism.MainNotions.N.PreambleDegrees.finrank_maxUnramifiedSubfield_padicFinExt_pos K).ne'⟩
    | (haveI := Formalism.MainNotions.WachCoordinates.Br.finiteDimensional_max_unramified K; exact ⟨Module.finrank_pos.ne'⟩)
    | (haveI := FiniteDimensional.left ℚ_[l] ↥(K0 K) ↥K.1; exact ⟨Module.finrank_pos.ne'⟩)
  refine ⟨sK l K, h', Nat.mul_div_cancel' (hd l hl K LL hG), hh1, hh', Finset.univ.biUnion s₀, ?_, ?_, ?_⟩
  · calc (Finset.univ.biUnion s₀).card ≤ ∑ c, (s₀ c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : ZMod (finrank ℚ_[l] ↥(K0 K)), eK K * (eK K + 1) * m :=
        Finset.sum_le_sum fun c _ => hs₀card c
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
        ring
  · intro x hx
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    exact hs₀sub c hc
  · intro p hp
    have hk := annihilation_of_scaled_spans _ _ _ s₀ hB _ _ p (hSp p hp) (fun c x hx => hs₀J c x hx)
    have hY : (l ^ YA l (eK K) (sK l K) h' S η₁ : ℕ) • p ∈
        Submodule.span ↥(OL LL) ((Finset.univ.biUnion s₀ : Finset _) : Set (↥(GK K) → T₂.V)) ⊔
          F.ImF ((D.loc l).PD K) := by
      rw [YA_split, pow_add, mul_comm, mul_smul]
      exact hk
    have e1 : YA l (eK K) (sK l K) h' S η =
        (YA l (eK K) (sK l K) h' S η - YA l (eK K) (sK l K) h' S η₁) + YA l (eK K) (sK l K) h' S η₁ :=
      (Nat.sub_add_cancel (YA_mono l (eK K) (sK l K) h' S hη)).symm
    rw [e1, pow_add, mul_smul]
    exact nsmul_mem hY _
end Formalism.MainNotions.N.Ln34
