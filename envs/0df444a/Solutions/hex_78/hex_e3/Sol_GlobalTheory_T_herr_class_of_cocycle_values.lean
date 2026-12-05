-- Prove2me | solution 1 for GlobalTheory.T.herr_class_of_cocycle_values
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:32:10.46981+00:00
-- url     : https://prove2.me/submissions/56c0ac7c-c788-423d-ba18-bc7e1b2de6c4

import Mathlib
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValues
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrClassOfCocycleValuesStatement
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_HWL_Coord_Lg_eq_zero_iff
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_HWL_Coord_Lg_inv
import Theorems.hex_7b.hex_7c.Thm_GlobalTheory_HWL_Coord_Lg_mul
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_HWL_Coord_Lg_neg
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_HWL_Coord_Lg_pow
import Theorems.hex_f4.hex_7b.Thm_GlobalTheory_HWL_Coord_dvd_pow_sub_one
import Theorems.hex_3d.hex_33.Thm_GlobalTheory_HWL_Coord_exists_coord
import Theorems.hex_b7.hex_f6.Thm_GlobalTheory_HWL_Coord_le_v_iff
import Theorems.hex_3e.hex_03.Thm_GlobalTheory_HWL_Coord_mem_of_norm_Lg_lt
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_HWL_Coord_norm_Lg
import Theorems.hex_c7.hex_3c.Thm_GlobalTheory_HWL_Coord_norm_le_iff_dvd
import Theorems.hex_21.hex_61.Thm_GlobalTheory_HWL_Coord_norm_le_of_v_le
import Theorems.hex_61.hex_42.Thm_GlobalTheory_HWL_Coord_two_adic_cases
import Theorems.hex_99.hex_26.Thm_GlobalTheory_HWL_Coord_v_eq_iff
import Theorems.hex_17.hex_de.Thm_GlobalTheory_NL_CrystallineBase_cl_fit
import Theorems.hex_6a.hex_c1.Thm_GlobalTheory_NL_HerrClassUniq_cocycle_eq_lat
import Theorems.hex_40.hex_8a.Thm_GlobalTheory_NL_HerrClassUniq_val_eq_of_Zf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
namespace GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
section Sub
variable {S : Subgroup ℤ_[l]ˣ} {s d : ℕ}
theorem norm_Lg_le_of_max (hS : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ s ∣ (u : ℤ_[l]) - 1 → u ∈ S)
    (hd0 : d ≠ 0) (hd : ∀ z ∈ S, (∃ k : ℕ, 0 < k ∧ z ^ k = 1) → z ^ d = 1) {a : ℤ_[l]ˣ} (ha : a ∈ S)
    (hmax : ∀ b ∈ S, ‖((b ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1‖ ≤ ‖((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1‖)
    {b : ℤ_[l]ˣ} (hb : b ∈ S) : ‖large₂ b‖ ≤ ‖large₂ a‖ := by
  have main : ∀ j : ℕ, 1 ≤ j → (l = 2 → 2 ≤ j) →
      (l : ℤ_[l]) ^ j ∣ ((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1 → ‖large₂ b‖ ≤ ‖large₂ a‖ := by
    intro j h1 h2 hj
    rw [← norm_le_iff_dvd] at hj
    have h3 := hmax b hb
    rw [← norm_Lg h1 h2 _ hj, ← norm_Lg h1 h2 _ ((hmax b hb).trans hj), Lg_pow, Lg_pow, norm_mul,
      norm_mul] at h3
    have h4 : 0 < ‖(d : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hd0)
    exact le_of_mul_le_mul_left h3 h4
  by_cases h : l = 2
  swap
  · exact main 1 le_rfl (fun h' => absurd h' h) (by rw [pow_one]; exact dvd_pow_sub_one hS hd ha)
  by_cases h4 : (l : ℤ_[l]) ^ 2 ∣ ((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1
  · exact main 2 (by norm_num) (fun _ => le_rfl) h4
  have hdv : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ 2 ∣ (u : ℤ_[l]) - 1 →
      (l : ℤ_[l]) ^ 2 ∣ ((u ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1 := by
    intro u hu
    have := sub_dvd_pow_sub_pow (u : ℤ_[l]) 1 d
    rw [one_pow] at this
    exact hu.trans this
  have ha' := (two_adic_cases h a).resolve_left fun h' => h4 (hdv a h')
  by_contra hlt
  rw [not_le] at hlt
  have hna : -a ∈ S := by
    rcases two_adic_cases h b with hb' | hb'
    · exact mem_of_norm_Lg_lt (by norm_num) (fun _ => le_rfl) hS hb hb' ha' (by rwa [Lg_neg])
    · refine mem_of_norm_Lg_lt (by norm_num) (fun _ => le_rfl) hS (S.mul_mem hb ha) ?_ ha' ?_
      · have e : ((b * a : ℤ_[l]ˣ) : ℤ_[l]) - 1 = (((-b : ℤ_[l]ˣ) : ℤ_[l]) - 1) * ((-a : ℤ_[l]ˣ) : ℤ_[l]) +
            (((-a : ℤ_[l]ˣ) : ℤ_[l]) - 1) := by
          simp only [Units.val_mul, Units.val_neg]; ring
        rw [e]
        exact dvd_add (hb'.mul_right _) ha'
      · rw [Lg_neg, Lg_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne']
        exact lt_max_of_lt_left hlt
  have hm1 : (-1 : ℤ_[l]ˣ) ∈ S := by
    have := S.mul_mem hna (S.inv_mem ha)
    rwa [neg_mul, mul_inv_cancel] at this
  have h5 := hd _ hm1 ⟨2, by norm_num, by simp⟩
  have h6 := hdv _ ha'
  rw [neg_pow, h5, one_mul] at h6
  exact h4 h6
end Sub
end GlobalTheory.HWL.Coord
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
namespace GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
set_option maxHeartbeats 1600000
theorem exists_gamma_coordinates : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ Γ : GamS P K s LL, (∃ lam : ↥Γ.GKs →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ (g : ↥(GK K)) = 1) ∧ (∀ g, lam g = Multiplicative.ofAdd 1 ↔ Γ.resΓ (g : ↥(GK K)) = Γ.gam) ∧ (∃ g, lam g = Multiplicative.ofAdd 1) ∧ IsClosed (Γ.GKs : Set ↥(GK K))) ∧ ∃ lam : ↥(GK K) →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ g ∈ Γ.DelF) ∧ (∀ g, Γ.resΓ g = Γ.gamK → lam g = Multiplicative.ofAdd 1) := by
  intro l hl P K s LL hg Γ
  obtain ⟨hs1, hs2, hK, -⟩ := hg
  obtain ⟨χ₀, hχ₀, hc₀, hon⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
  let χ : ↥(GK K) →* ℤ_[l]ˣ := χ₀.comp (GK K).subtype
  have hc : Continuous χ := hc₀.comp continuous_subtype_val
  have hPD : ∀ g, ((P.PD K).χ g : ℚ_[l]) = ((χ g : ℤ_[l]) : ℚ_[l]) := fun g => by
    rw [P.PD_χ]; exact (hχ₀ _).symm
  have hres : ∀ g, algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ (Γ.resΓ g) : ↥(OL LL)) =
      algebraMap ℚ_[l] ↥LL.1 ((χ g : ℤ_[l]) : ℚ_[l]) := fun g => by rw [Γ.χΓ_res, hPD]
  have hker : ∀ g, Γ.resΓ g = 1 ↔ χ g = 1 := by
    intro g
    constructor
    · intro h
      have := hres g
      rw [h, Γ.χΓ.map_one, Units.val_one, RingHom.map_one, eq_comm,
        map_eq_one_iff _ (algebraMap ℚ_[l] ↥LL.1).injective] at this
      exact Units.ext (Subtype.ext this)
    · intro h
      have := hres g
      rw [h, Units.val_one, PadicInt.coe_one, RingHom.map_one] at this
      refine Γ.χΓ_inj (Eq.trans ?_ Γ.χΓ.map_one.symm)
      exact Units.ext (Subtype.ext this)
  have heq : ∀ g g', Γ.resΓ g = Γ.resΓ g' ↔ χ g = χ g' := by
    intro g g'
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hker, map_mul, map_inv, mul_inv_eq_one]
  have hs : ((s : ℕ) : WithTop ℚ) = (((s : ℤ) : ℚ) : WithTop ℚ) := by simp
  have hmem : ∀ g, g ∈ Γ.GKs ↔ ‖(χ g : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(s : ℤ)) := by
    intro g
    rw [Γ.GKs_def, hPD, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, hs, le_v_iff]
    rfl
  obtain ⟨g₀, hg₀⟩ := Γ.resΓ_onto Γ.gam
  have hn₀ : ‖(χ g₀ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) := by
    have := Γ.gam_gen
    rw [← hg₀, hres, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, hs, v_eq_iff] at this
    exact this
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  have hL₀ : large₂ (χ g₀) ≠ 0 := by
    rw [← norm_pos_iff, norm_Lg hs1 hs2 _ hn₀.le, hn₀]
    positivity
  have hz : ∀ g ∈ Γ.GKs, large₂ (χ g) = 0 ↔ Γ.resΓ g = 1 := by
    intro g hg
    rw [hker, ← norm_eq_zero, norm_Lg hs1 hs2 _ ((hmem g).1 hg), norm_eq_zero, sub_eq_zero,
      Units.val_eq_one]
  have hm₀ : g₀ ∈ Γ.GKs := (hmem g₀).2 hn₀.le
  have hΔ : ∀ g, Γ.resΓ g ∈ Γ.DelF ↔ ∃ k : ℕ, 0 < k ∧ χ g ^ k = 1 := by
    intro g
    simp only [Γ.DelF_def, ← map_pow, hker]
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, h1, h2, h3⟩ := exists_coord (χ.comp Γ.GKs.subtype) (hc.comp continuous_subtype_val)
      ⟨g₀, hm₀⟩ hL₀ (fun g => by
        change ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₀)‖
        rw [norm_Lg hs1 hs2 _ hn₀.le, hn₀, norm_Lg hs1 hs2 _ ((hmem g).1 g.2)]
        exact (hmem g).1 g.2)
    refine ⟨lam, h1, fun g => (h2 g).trans (hz g g.2), fun g => (h3 g).trans ?_,
      ⟨⟨g₀, hm₀⟩, (h3 _).2 rfl⟩, ?_⟩
    · change large₂ (χ g) = large₂ (χ g₀) ↔ _
      have := hz _ (Γ.GKs.mul_mem g.2 (Γ.GKs.inv_mem hm₀))
      rwa [map_mul, map_inv, Lg_mul, Lg_inv, map_mul, map_inv, mul_inv_eq_one, hg₀,
        ← sub_eq_add_neg, sub_eq_zero] at this
    · have e : (Γ.GKs : Set ↥(GK K)) = {g | ‖(χ g : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(s : ℤ))} :=
        Set.ext hmem
      rw [e]
      exact isClosed_le (((Units.continuous_val (M := ℤ_[l])).comp hc).sub continuous_const).norm
        continuous_const
  · obtain ⟨g₁, hg₁⟩ := Γ.resΓ_onto Γ.gamK
    have hcard : Γ.DelF.card = Nat.card (CommGroup.torsion Γ.Gam) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [Γ.DelF_def, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    have hle : ∀ g, ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₁)‖ := by
      intro g
      refine norm_Lg_le_of_max (S := χ.range) (s := s) (d := Γ.DelF.card) ?_ ?_ ?_ ⟨g₁, rfl⟩ ?_
        ⟨g, rfl⟩
      · intro u hu
        obtain ⟨g, hg, h⟩ := hon K s hK u hu
        exact ⟨⟨g, hg⟩, h⟩
      · exact Finset.card_ne_zero_of_mem ((Γ.DelF_def 1).2 ⟨1, one_pos, one_pow _⟩)
      · rintro _ ⟨g, rfl⟩ hz
        have h1 := (Γ.DelF_def _).1 ((hΔ g).2 hz)
        rw [← isOfFinOrder_iff_pow_eq_one, ← CommGroup.mem_torsion] at h1
        rw [← map_pow, ← hker, map_pow, hcard]
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h1⟩ : CommGroup.torsion Γ.Gam)))
      · rintro _ ⟨g, rfl⟩
        have := Γ.gamK_gen (Γ.resΓ g)
        rw [← hg₁, map_pow, map_pow, hres, hres, ← map_pow, ← map_pow,
          ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, ← map_sub] at this
        exact norm_le_of_v_le P LL this
    have hL₁ : large₂ (χ g₁) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hL₀).trans_le (hle g₀))
    obtain ⟨lam, h1, h2, h3⟩ := exists_coord χ hc g₁ hL₁ hle
    refine ⟨lam, h1, fun g => ?_, fun g hg => ?_⟩
    · rw [h2, hΔ, Lg_eq_zero_iff]
    · rw [h3, (heq g g₁).1 (hg.trans hg₁.symm)]
end GlobalTheory.HWL.Coord
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
namespace GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
theorem lam_exists (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) :
    ∃ lam : ↥((HW l).W K s LL h).GKs →* Multiplicative ℤ_[l], Continuous lam ∧
      (∀ g : ↥((HW l).W K s LL h).GKs, lam g = 1 ↔ ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = 1) ∧
      (∀ g : ↥((HW l).W K s LL h).GKs, lam g = Multiplicative.ofAdd 1 ↔ ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = ((HW l).W K s LL h).gam) ∧
      (∃ g : ↥((HW l).W K s LL h).GKs, lam g = Multiplicative.ofAdd 1) ∧ IsClosed (((HW l).W K s LL h).GKs : Set ↥(GK K)) :=
  (GlobalTheory.HWL.Coord.exists_gamma_coordinates l (D.loc l) K s LL h (gamOf ((HW l).W K s LL h) ((HW l).W_s K s LL h))).1
end GlobalTheory.NL.CrystallineBase
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
namespace GlobalTheory.NL.HerrClassUniq
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 2000000
theorem class_of_values : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (T : Lt K LL) (c : ↥(latticeCocycles (resLat T ((HW l).W K s LL h).GKs))) (b : TW (RW LL) T) (y z : ((HW l).W K s LL h).DD T) (hyz : (y, z) ∈ ((HW l).W K s LL h).divisibleCocycles T) (g₀ : ↥((HW l).W K s LL h).GKs), ((HW l).W K s LL h).resΓ (g₀ : ↥(GK K)) = ((HW l).W K s LL h).gam → TWmap (φRW LL) T b - b = ((F l).E K s LL h).tie.jD T y → (∀ g : ↥((HW l).W K s LL h).GKs, ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = 1 → Zf (D.locA l) T ((HW l).W K s LL h).GKs c b g = 0) → Zf (D.locA l) T ((HW l).W K s LL h).GKs c b g₀ = ((F l).E K s LL h).tie.jD T z → Submodule.Quotient.mk c = ((HW l).W K s LL h).cl T ⟨(y, z), hyz⟩ := by
  intro D HW F l _ K s LL h T c b y z hyz g₀ hg₀ hb hk hz
  refine (cl_fit D HW F K s LL h T y z hyz b hb).elim fun cW hW => ?_
  refine (lam_exists D HW K s LL h).elim fun lam hl => ?_
  have e : c = cW := cocycle_eq_lat T _ hl.2.2.2.2 c cW lam hl.1 g₀ ((hl.2.2.1 g₀).2 hg₀)
    (fun g hg => val_eq_of_Zf (D.locA l) T _ c cW b g
      ((hk g ((hl.2.1 g).1 hg)).trans (hW.2.1 g ((hl.2.1 g).1 hg)).symm))
    (val_eq_of_Zf (D.locA l) T _ c cW b g₀ (hz.trans (hW.2.2 g₀ hg₀).symm))
  exact (congrArg Submodule.Quotient.mk e).trans hW.1
end GlobalTheory.NL.HerrClassUniq
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.NL.CrystallineBase
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (T : Lt K LL) (c : ↥(latticeCocycles (resLat T ((HW l).W K s LL h).GKs))) (b : TW (RW LL) T) (y z : ((HW l).W K s LL h).DD T) (hyz : (y, z) ∈ ((HW l).W K s LL h).divisibleCocycles T) (g₀ : ↥((HW l).W K s LL h).GKs), ((HW l).W K s LL h).resΓ (g₀ : ↥(GK K)) = ((HW l).W K s LL h).gam → TWmap (φRW LL) T b - b = ((F l).E K s LL h).tie.jD T y → (∀ g : ↥((HW l).W K s LL h).GKs, ((HW l).W K s LL h).resΓ (g : ↥(GK K)) = 1 → Zf (D.locA l) T ((HW l).W K s LL h).GKs c b g = 0) → Zf (D.locA l) T ((HW l).W K s LL h).GKs c b g₀ = ((F l).E K s LL h).tie.jD T z → Submodule.Quotient.mk c = ((HW l).W K s LL h).cl T ⟨(y, z), hyz⟩ := by
  first | exact @GlobalTheory.NL.HerrClassUniq.class_of_values | exact GlobalTheory.NL.HerrClassUniq.class_of_values | (intros; apply GlobalTheory.NL.HerrClassUniq.class_of_values <;> assumption)
