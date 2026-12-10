-- Prove2me | solution 1 for Mata2024.lemma4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:37:54.068471+00:00
-- url     : https://prove2.me/submissions/6eda0f69-608a-4184-86a2-a5455bc089af
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_45.Thm_Mata2024_map_value_bounds
import Theorems.hex_f8.hex_65.Thm_Mata2024_proposition4_3
import Theorems.hex_86.hex_ad.Thm_Mata2024_Bridges_switchCashUpperBoundWithEnvelope
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  ∃ lo hi : ℝ → E → ℝ,
    Dspace S β lo ∧ Dspace S β hi ∧ supDist lo hi < ⊤ ∧
    (∀ x ≥ 0, ∀ i, lo x i = x+V S β 0 i ∧ lo x i ≤ V S β x i ∧ V S β x i ≤ hi x i) ∧
    ∃ C : E → ℝ, ∀ x ≥ 0, ∀ i, hi x i = x+C i := by
  classical
  let A (a : E → ℝ) (x : ℝ) (i : E) := x+a i
  have hD (a : E → ℝ) : Dspace S β (A a) := by
    have hB : Bspace (A a) := by
      intro i
      refine ⟨(continuous_id.add continuous_const).continuousOn,1+|a i|,?_⟩
      intro x hx
      change |x+a i| ≤ _
      exact (abs_add_le x (a i)).trans (by rw [abs_of_nonneg hx]; nlinarith [mul_nonneg (abs_nonneg (a i)) hx])
    apply Mata2024.proposition4_3 S hS β hβ _ hB
    intro i
    refine ⟨⟨convex_Ici _,?_⟩,?_,1,by norm_num,?_⟩
    · intro x hx y hy d e hd he hde
      simp only [A,smul_eq_mul]
      have hd' := congrArg (fun q : ℝ => q*a i) hde
      simp only [add_mul,one_mul] at hd'
      linarith
    · intro x hx y hxy
      simp only [A,add_sub_add_right_eq_sub]
      exact ⟨sub_nonneg.mpr hxy,by
        simpa using mul_le_mul_of_nonneg_right hβ.le (sub_nonneg.mpr hxy)⟩
    · have hSlope (x : ℝ) : rightSlope (fun x => A a x i) x = 1 := by
        have h1 : (fun δ : ℝ => (A a (x+δ) i-A a x i)/δ) =ᶠ[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ)) := by
          filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with δ hδ
          have hd : 0 < δ := hδ
          simp [A,hd.ne']
        exact ((tendsto_congr' h1).mpr tendsto_const_nhds).limUnder_eq
      have heq : rightSlope (fun x => A a x i) = (fun _ => (1:ℝ)) := funext hSlope
      change Tendsto (rightSlope (fun x => A a x i)) atTop (𝓝 1)
      rw [heq]
      exact tendsto_const_nhds
  have hUpper : ∃ C : E → ℝ, ∀ x ≥ 0, ∀ i, V S β x i ≤ x+C i := by
    have hcash := Mata2024.Bridges.switchCashUpperBoundWithEnvelope S hS
    classical
    have H (i : E) := hcash i
    let B (i : E) := Classical.choose (H i)
    have hB (i : E) : B i < ⊤ := (Classical.choose_spec (H i)).1
    refine ⟨fun i => (B i).toReal,?_⟩
    intro x hx i
    apply EReal.coe_le_coe_iff.mp
    rw [← (Mata2024.map_value_bounds S hS β hβ).2.1 x hx i]
    unfold switchOpt
    apply iSup_le
    intro ⟨π,hπ⟩
    let L := switchNPV S i π.L
    let R := switchNPV S i π.R
    have hR : R < ⊤ := hπ.2.2
    have hS' := (Classical.choose_spec (H i)).2 x hx π hπ
    have hF : ENNReal.ofReal x+B i+R < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hB i⟩,hR⟩
    have hL : L < ⊤ := hS'.trans_lt hF
    have H₁ := ENNReal.toReal_mono hF.ne hS'
    change L.toReal ≤ (ENNReal.ofReal x+B i+R).toReal at H₁
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,(hB i).ne⟩) hR.ne,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hB i).ne,ENNReal.toReal_ofReal hx] at H₁
    change (L : EReal) - (β : EReal)*(R : EReal) ≤ _
    rw [← EReal.coe_ennreal_toReal hL.ne,← EReal.coe_ennreal_toReal hR.ne,← EReal.coe_mul,
      ← EReal.coe_sub,EReal.coe_le_coe_iff]
    nlinarith [ENNReal.toReal_nonneg (a := R)]
  obtain ⟨C,hC⟩ := hUpper
  have hlow (x : ℝ) (hx : 0 ≤ x) (i : E) : x+V S β 0 i ≤ V S β x i := by
    have h := (Mata2024.map_value_bounds S hS β hβ).2.2.1 i 0 x le_rfl hx
    linarith [h.1]
  refine ⟨A (V S β 0),A C,hD _,hD _,?_,?_,C,fun x hx i => rfl⟩
  · let d := ∑ i : E, |V S β 0 i - C i|
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := d))
    unfold supDist
    apply iSup_le
    intro x
    apply iSup_le
    intro i
    by_cases hx : 0 ≤ x
    · simp only [if_pos hx,A,add_sub_add_left_eq_sub]
      exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i => |V S β 0 i - C i|)
        (fun j hj => abs_nonneg _) (Finset.mem_univ i))
    · simp [hx]
  · exact fun x hx i => ⟨rfl,hlow x hx i,hC x hx i⟩
