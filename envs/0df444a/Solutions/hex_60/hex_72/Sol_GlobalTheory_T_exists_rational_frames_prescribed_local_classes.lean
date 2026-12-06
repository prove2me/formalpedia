-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_frames_prescribed_local_classes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:28:04.929313+00:00
-- url     : https://prove2.me/submissions/46441cfa-c730-4730-b4cb-acf1f2d0c157

import Mathlib
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClasses
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClassesStatement
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_LocFacts_isUnit_localConstant
import Theorems.hex_3f.hex_c0.Thm_Formalism_L2_SG_Pf_LocFacts_lf_mem_pow
import Theorems.hex_84.hex_8f.Thm_GlobalTheory_FlagChange_flag_change
import Theorems.hex_22.hex_a7.Thm_GlobalTheory_FrameChoice_chg_of
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_FrameChoice_theta_alg_mem
import Theorems.hex_1b.hex_16.Thm_GlobalTheory_FrameChoice_theta_ne
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_FrameChoice_uni_conj
import Theorems.hex_24.hex_96.Thm_GlobalTheory_FrameChoice_uni_det
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_FrameChoice_uni_inv
import Theorems.hex_e8.hex_9e.Thm_GlobalTheory_FrameChoice_uni_map
import Theorems.hex_4c.hex_70.Thm_GlobalTheory_FrameChoice_uni_mul
import Theorems.hex_cf.hex_e2.Thm_GlobalTheory_FrameChoice_uni_one
import Theorems.hex_f3.hex_0b.Thm_GlobalTheory_HL_pattern_strong_approx
import Theorems.hex_5c.hex_75.Thm_trace_dual_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Loc
variable {D : D7}
private theorem isUnit_algebraMap_δ_mul_uP (Z : LocDat D) (p : PlF D) :
    IsUnit (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * (D.s.atP p).ιE (uP p : D.host.E)) :=
  LocFacts.isUnit_localConstant p Z
end Loc
end GlobalTheory.FrameChoice
end
end
section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Loc
variable {D : D7}
private theorem isUnit_frFac' (Z : LocDat D) (p : PlF D) (a : Fin (D.R.rS + 1)) : IsUnit (frFac Z.δ p a) := by
  obtain ⟨u, hu⟩ := isUnit_algebraMap_δ_mul_uP Z p
  simp only [frFac]
  rw [← hu, ← Units.val_pow_eq_pow_val, Ring.inverse_unit]
  exact Units.isUnit _
end Loc
end GlobalTheory.FrameChoice
end
end
section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Loc
variable {D : D7}
theorem chg_scaled (Z : LocDat D) (p : PlF D) {f g : Fin (D.R.rS + 1) → (VS D).V}
    {t : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E} (h : Chg f t g) :
    Chg (scaled Z p f) (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE *
      Matrix.diagonal (frFac Z.δ p)) (scaled Z p g) := by
  intro b
  simp only [scaled, h b, map_sum, baseChange_smul₂, Finset.smul_sum, smul_smul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have hu := Ring.inverse_mul_cancel _ (isUnit_frFac' Z p a)
  linear_combination (-(frFac Z.δ p b * (D.s.atP p).ιE (t a b))) * hu
end Loc
end GlobalTheory.FrameChoice
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem dualLoc_holds : DualLoc := trace_dual_local
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Loc
variable {D : D7}
private theorem algebraMap_δ_mul_uP_mem_O (Z : LocDat D) (p : PlF D) :
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * (D.s.atP p).ιE (uP p : D.host.E) ∈ (Z.M p).L.O := by
  have h0 : ddS D ≠ 0 := by
    unfold ddS
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact Ideal.map_ne_bot_of_ne_bot (differentIdeal_ne_bot (A := ℤ))
  have hle0 : ddS D ≤ 1 := by
    unfold ddS
    exact FractionalIdeal.coeIdeal_le_one
  have h1 : (1 : D.host.E) ∈ (ddS D)⁻¹ ^ 1 := by
    rw [pow_one]
    have hle := FractionalIdeal.inv_anti_mono h0 one_ne_zero hle0
    rw [inv_one] at hle
    exact FractionalIdeal.one_le.mp hle
  obtain ⟨-, -, -, hO, -⟩ := Z.agree p
  have h2 := LocFacts.lf_mem_pow p dualLoc_holds Z 1 1 h1
  simp only [map_one, one_mul, pow_one] at h2
  rw [hO]
  exact h2
end Loc
end GlobalTheory.FrameChoice
end
end
section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Glob
variable {D : D7}
theorem one_flag (Z : LocDat D) {T : D.host.E} (hT : T ≠ 0) (F : LFlag (VS D) D.R.rS T)
    (P : Finset (PlF D)) (f : ∀ p : PlF D, Fin (D.R.rS + 1) → Vp D p)
    (hf : ∀ p ∈ P, Tri (D.s.atP p).Ep (scaled Z p (frame F)) (f p)) :
    ∃ G : LFlag (VS D) D.R.rS T, Tri D.host.E (frame F) (frame G) ∧ G.zt = G.fl.z ∧
      (∀ p, p ∉ P → ∃ A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep, Uni A ∧
        (∀ a b, A a b ∈ (Z.M p).L.O) ∧ Chg (scaled Z p (frame F)) A (scaled Z p (frame G))) ∧
      ∀ p ∈ P, ∃ A : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep, Uni A ∧
        (∀ a b, ∃ o ∈ (Z.M p).L.O, A a b - (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b =
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Formalism.MainNotions.S.LocNG.theta (Z.M p)) * o) ∧
        Chg (f p) A (scaled Z p (frame G)) := by
  classical
  have hψφ : ∀ p a, Ring.inverse (frFac Z.δ p a) * frFac Z.δ p a = 1 :=
    fun p a => Ring.inverse_mul_cancel _ (isUnit_frFac' Z p a)
  have hφψ : ∀ p a, frFac Z.δ p a * Ring.inverse (frFac Z.δ p a) = 1 :=
    fun p a => Ring.mul_inverse_cancel _ (isUnit_frFac' Z p a)
  have hdd : ∀ p : PlF D, Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * Matrix.diagonal (frFac Z.δ p) = 1 := fun p => by
    rw [Matrix.diagonal_mul_diagonal]; simp only [hψφ]; exact Matrix.diagonal_one
  have hdd' : ∀ p : PlF D, Matrix.diagonal (frFac Z.δ p) * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) = 1 := fun p => by
    rw [Matrix.diagonal_mul_diagonal]; simp only [hφψ]; exact Matrix.diagonal_one
  have hint : ∀ (p : PlF D) (a b : Fin (D.R.rS + 1)), a ≤ b →
      Ring.inverse (frFac Z.δ p a) * frFac Z.δ p b ∈ (Z.M p).L.O := by
    intro p a b hab
    obtain ⟨u, hu⟩ := isUnit_algebraMap_δ_mul_uP Z p
    have hy := algebraMap_δ_mul_uP_mem_O Z p
    rw [← hu] at hy
    simp only [frFac]
    rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Ring.inverse_unit, Ring.inverse_unit,
      Ring.inverse_unit, inv_inv]
    have hk : D.R.rS - (a : ℕ) = ((b : ℕ) - a) + (D.R.rS - b) := by
      have h1 := b.isLt
      have h2 : (a : ℕ) ≤ b := hab
      omega
    rw [hk, ← Units.val_mul, pow_add, mul_inv_cancel_right, Units.val_pow_eq_pow_val]
    exact pow_mem hy _
  have hB : ∀ p : PlF D, ∃ B : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep,
      Uni B ∧ (p ∈ P → Chg (scaled Z p (frame F)) B (f p)) ∧ (p ∉ P → B = 1) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨B, hBu, hBc⟩ := hf p hp
      exact ⟨B, hBu, fun _ => hBc, fun h => absurd hp h⟩
    · exact ⟨1, uni_one, fun h => absurd h hp, fun _ => rfl⟩
  choose B hBu hBc hB1 using hB
  have hdet : ∀ p, IsUnit (B p).det := fun p => by rw [uni_det (hBu p)]; exact isUnit_one
  have hsU : ∀ p : PlF D, Uni (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) :=
    fun p => uni_conj (hBu p) (frFac Z.δ p) (fun a => Ring.inverse (frFac Z.δ p a)) (hφψ p)
  obtain ⟨c, hcP, hcN⟩ : ∃ c : ∀ p : PlF D, ((D.s.atP p).Fp)ˣ,
      (∀ p ∈ P, ((c p : (D.s.atP p).Fp)) = Formalism.MainNotions.S.LocNG.theta (Z.M p)) ∧ (∀ p, p ∉ P → c p = 1) :=
    ⟨fun p => if p ∈ P then Units.mk0 (Formalism.MainNotions.S.LocNG.theta (Z.M p)) (theta_ne Z p) else 1,
      fun p hp => by simp [hp], fun p hp => by simp [hp]⟩
  have hcfin : {p : PlF D | ¬ ∃ u : (𝒪[(D.s.atP p).Fp])ˣ, ((u : 𝒪[(D.s.atP p).Fp]) : (D.s.atP p).Fp) = c p}.Finite := by
    refine P.finite_toSet.subset fun p hp => ?_
    by_contra hpP
    exact hp ⟨1, by rw [hcN p hpP]; simp⟩
  have hpat : ∀ (p : PlF D) (i j : Fin (D.R.rS + 1)), ¬ i < j → (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) i j = if i = j then 1 else 0 := by
    intro p i j hij
    rcases (not_lt.mp hij).lt_or_eq with h | h
    · rw [if_neg (ne_of_gt h)]; exact (hsU p).1 i j h
    · rw [h, if_pos rfl]; exact (hsU p).2 i
  obtain ⟨t, ht, hts⟩ : ∃ t : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E,
      (∀ i j, ¬ i < j → t i j = if i = j then 1 else 0) ∧
      ∀ (p : PlF D) (i j : Fin (D.R.rS + 1)), ∃ o ∈ (Z.M p).L.O,
        ((Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ * t.map (D.s.atP p).ιE - 1) i j =
          algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (c p : (D.s.atP p).Fp) * o := by
    refine GlobalTheory.HL.pattern_strong_approx (GlobalTheory.HL.placesOf Z) (D.R.rS + 1) (fun i j => i < j) (fun i j h => h)
      (fun i j l h1 h2 => h1.trans h2) c hcfin (fun p => Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) hpat ?_
    refine P.finite_toSet.subset fun p hp => ?_
    by_contra hpP
    apply hp
    intro i j
    show (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a))) i j ∈ (Z.M p).L.O
    rw [hB1 p hpP, mul_one, hdd' p, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have htu : Uni t := ⟨fun a b hab => by rw [ht a b (not_lt.mpr hab.le), if_neg (ne_of_gt hab)],
    fun a => by rw [ht a a (lt_irrefl a), if_pos rfl]⟩
  obtain ⟨F₁, hF₁⟩ := (GlobalTheory.FlagChange.flag_change D F hT).1 t htu
  have hsc : ∀ p : PlF D, Chg (scaled Z p (frame F)) (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p)) (scaled Z p (frame F₁)) :=
    fun p => chg_scaled Z p hF₁
  refine ⟨⟨F₁.fl, F₁.fl.z⟩, ⟨t, htu, hF₁⟩, rfl, fun p hp => ?_, fun p hp => ?_⟩
  · refine ⟨Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p), uni_conj (uni_map _ htu) _ _ (hψφ p), fun a b => ?_, hsc p⟩
    obtain ⟨o, ho, heq⟩ := hts p a b
    rw [hB1 p hp, mul_one, hdd' p,
      show ((1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep))⁻¹ = 1 from Matrix.inv_eq_left_inv (mul_one 1), one_mul, hcN p hp, Units.val_one, map_one, one_mul,
      Matrix.sub_apply, Matrix.map_apply] at heq
    have hti : (D.s.atP p).ιE (t a b) ∈ (Z.M p).L.O := by
      rw [← sub_add_cancel ((D.s.atP p).ιE (t a b)) ((1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b), heq]
      refine add_mem ho ?_
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    rcases lt_or_ge b a with hab | hab
    · rw [htu.1 a b hab, map_zero, mul_zero, zero_mul]; exact zero_mem _
    · rw [mul_right_comm]; exact mul_mem (hint p a b hab) hti
  · have hsinv : (Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ = Matrix.diagonal (frFac Z.δ p) * (B p)⁻¹ * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) := by
      apply Matrix.inv_eq_right_inv
      calc Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * (Matrix.diagonal (frFac Z.δ p) * (B p)⁻¹ * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))
          = Matrix.diagonal (frFac Z.δ p) * (B p * (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * Matrix.diagonal (frFac Z.δ p)) * (B p)⁻¹) * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) := by simp only [mul_assoc]
        _ = 1 := by rw [hdd p, mul_one, Matrix.mul_nonsing_inv _ (hdet p), mul_one, hdd' p]
    have hA : (B p)⁻¹ * (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p)) - 1 =
        Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * ((Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ * t.map (D.s.atP p).ιE - 1) * Matrix.diagonal (frFac Z.δ p) := by
      rw [hsinv, mul_sub, sub_mul, mul_one, hdd p]
      simp only [← mul_assoc]
      rw [hdd p, one_mul]
    refine ⟨(B p)⁻¹ * (Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)) * t.map (D.s.atP p).ιE * Matrix.diagonal (frFac Z.δ p)),
      uni_mul (uni_inv (hBu p)) (uni_conj (uni_map _ htu) _ _ (hψφ p)), fun a b => ?_, ?_⟩
    · have hE := congrFun (congrFun hA a) b
      rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
      rcases lt_or_ge a b with hab | hab
      · obtain ⟨o, ho, ho'⟩ := hts p a b
        refine ⟨Ring.inverse (frFac Z.δ p a) * frFac Z.δ p b * o, mul_mem (hint p a b hab.le) ho, ?_⟩
        rw [hE, ho', hcP p hp]
        ring
      · have hU := uni_mul (uni_inv (hsU p)) (uni_map (D.s.atP p).ιE htu)
        have h0 : ((Matrix.diagonal (frFac Z.δ p) * B p * Matrix.diagonal (fun a => Ring.inverse (frFac Z.δ p a)))⁻¹ * t.map (D.s.atP p).ιE - 1) a b = 0 := by
          rw [Matrix.sub_apply]
          rcases hab.lt_or_eq with h | h
          · rw [hU.1 a b h, Matrix.one_apply_ne (ne_of_gt h), sub_zero]
          · rw [h, hU.2, Matrix.one_apply_eq, sub_self]
        refine ⟨0, zero_mem _, ?_⟩
        rw [hE, h0, mul_zero, zero_mul, mul_zero]
    · refine chg_of (hBc p hp) ?_
      rw [← mul_assoc, Matrix.mul_nonsing_inv _ (hdet p), one_mul]
      exact hsc p
end Glob
end GlobalTheory.FrameChoice
end
end
section
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FrameChoice
section Glob
variable {D : D7}
theorem choose_frames : ∀ (D : D7) (Z : LocDat D) (u u' : D.what₂.Word) (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D))
    (f f' : ∀ p : PlF D, Fin (D.R.rS + 1) → Vp D p),
    (∀ p ∈ P, Tri (D.s.atP p).Ep (scaled Z p (frame F)) (f p) ∧ Tri (D.s.atP p).Ep (scaled Z p (frame F')) (f' p)) →
    ∃ (G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)),
      StdOff Z P F G F' G' ∧ ∀ p ∈ P, ∃ A A' : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep,
        Uni A ∧ Uni A' ∧ (∀ a b, A a b ∈ (Z.M p).L.O ∧ A' a b ∈ (Z.M p).L.O ∧
          A a b - A' a b ∈ Submodule.span (Z.M p).L.O
            {algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (LocNG.theta (Z.M p))}) ∧
        Chg (f p) A (scaled Z p (frame G)) ∧ Chg (f' p) A' (scaled Z p (frame G')) := by
  intro D Z u u' F F' P f f' hff
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ :=
    one_flag Z (by exact Nat.cast_ne_zero.mpr (D.mem u).A.T_prime.ne_zero) F P f (fun p hp => (hff p hp).1)
  obtain ⟨G', hG1', hG2', hG3', hG4'⟩ :=
    one_flag Z (by exact Nat.cast_ne_zero.mpr (D.mem u').A.T_prime.ne_zero) F' P f' (fun p hp => (hff p hp).2)
  refine ⟨G, G', ⟨hG1, hG1', hG2, hG2', fun p hp => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨A, hA, hAO, hAc⟩ := hG3 p hp
    obtain ⟨A', hA', hAO', hAc'⟩ := hG3' p hp
    exact ⟨A, A', hA, hA', fun a b => ⟨hAO a b, hAO' a b⟩, hAc, hAc'⟩
  · obtain ⟨A, hA, hAθ, hAc⟩ := hG4 p hp
    obtain ⟨A', hA', hAθ', hAc'⟩ := hG4' p hp
    refine ⟨A, A', hA, hA', fun a b => ?_, hAc, hAc'⟩
    obtain ⟨o, ho, he⟩ := hAθ a b
    obtain ⟨o', ho', he'⟩ := hAθ' a b
    have hθ := theta_alg_mem Z p
    have h1 : (1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b ∈ (Z.M p).L.O := by
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_add_cancel (A a b) ((1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b), he]
      exact add_mem (mul_mem hθ ho) h1
    · rw [← sub_add_cancel (A' a b) ((1 : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep) a b), he']
      exact add_mem (mul_mem hθ ho') h1
    · rw [Submodule.mem_span_singleton]
      refine ⟨⟨o - o', sub_mem ho ho'⟩, ?_⟩
      rw [Subring.smul_def, smul_eq_mul]
      linear_combination he' - he
end Glob
end GlobalTheory.FrameChoice
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (Z : LocDat D) (u u' : D.what₂.Word) (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D)) (f f' : ∀ p : PlF D, Fin (D.R.rS + 1) → Vp D p), (∀ p ∈ P, Tri (D.s.atP p).Ep (scaled Z p (frame F)) (f p) ∧ Tri (D.s.atP p).Ep (scaled Z p (frame F')) (f' p)) → ∃ (G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)), StdOff Z P F G F' G' ∧ ∀ p ∈ P, ∃ A A' : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep, Uni A ∧ Uni A' ∧ (∀ a b, A a b ∈ (Z.M p).L.O ∧ A' a b ∈ (Z.M p).L.O ∧ A a b - A' a b ∈ Submodule.span (Z.M p).L.O {algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (LocNG.theta (Z.M p))}) ∧ Chg (f p) A (scaled Z p (frame G)) ∧ Chg (f' p) A' (scaled Z p (frame G')) := by
  first | exact @GlobalTheory.FrameChoice.choose_frames | exact GlobalTheory.FrameChoice.choose_frames | (intros; apply GlobalTheory.FrameChoice.choose_frames <;> assumption)
