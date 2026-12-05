-- Prove2me | solution 1 for Formalism.L2.SG.Pf.locUnram_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:51:46.90284+00:00
-- url     : https://prove2.me/submissions/5189896d-1db9-4a86-9a21-6ad57392312c

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_a3.hex_96.Thm_Formalism_L2_SG_Pf_LocModel_autP_thTriv
import Theorems.hex_54.hex_02.Thm_Formalism_L2_SG_Pf_LocModel_good_cofinite
import Theorems.hex_48.hex_33.Thm_Formalism_L2_SG_Pf_LocModel_good_place
import Theorems.hex_d5.hex_36.Thm_Formalism_L2_SG_Pf_LocModel_nIso_self_eq_one
import Theorems.hex_e5.hex_17.Thm_Formalism_L2_SG_Pf_LocModel_split_none_of_agree
import Theorems.hex_90.hex_ad.Thm_Formalism_L2_SG_Pf_LocModel_sub_iff_triv
import Theorems.hex_90.hex_d2.Thm_Formalism_L2_SG_Pf_LocUnramB_Mono_int
import Theorems.hex_7b.hex_f0.Thm_Formalism_L2_SG_Pf_LocUnramB_clsOf_triv
import Theorems.hex_3d.hex_a8.Thm_Formalism_L2_SG_Pf_LocUnramB_det_loU
import Theorems.hex_2a.hex_48.Thm_Formalism_L2_SG_Pf_LocUnramB_det_upU
import Theorems.hex_a0.hex_a9.Thm_Formalism_L2_SG_Pf_LocUnramB_int_mul
import Theorems.hex_a0.hex_c3.Thm_Formalism_L2_SG_Pf_LocUnramB_isGL_mul
import Theorems.hex_d5.hex_4e.Thm_Formalism_L2_SG_Pf_LocUnramB_isGL_of_det_one
import Theorems.hex_8f.hex_76.Thm_Formalism_L2_SG_Pf_LocUnramB_isLoU_of
import Theorems.hex_9b.hex_ac.Thm_Formalism_L2_SG_Pf_LocUnramB_isUpU_of
import Theorems.hex_b4.hex_2d.Thm_Formalism_L2_SG_Pf_LocUnramB_kkOrb_eq
import Theorems.hex_da.hex_17.Thm_Formalism_L2_SG_Pf_LocUnramB_loU_corner
import Theorems.hex_8b.hex_17.Thm_Formalism_L2_SG_Pf_LocUnramB_orb_int
import Theorems.hex_cf.hex_29.Thm_Formalism_L2_SG_Pf_LocUnramB_shift_isGL
import Theorems.hex_68.hex_5d.Thm_Formalism_L2_SG_Pf_LocUnramB_uLow_zero
import Theorems.hex_1b.hex_ba.Thm_Formalism_L2_SG_Pf_LocUnramB_uUp_zero
import Theorems.hex_97.hex_73.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isLowUni_uLow
import Theorems.hex_0e.hex_f4.Thm_Formalism_MainNotions_LocalModelPeriodLattices_isUpUni_uUp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
theorem local_unram (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) (p : PlF D) (hA : ∀ p, Agree δ M p)
    (hg : Good δ M w p) (hψ : ∀ x ∈ (M p).R, (M p).psiR x = 1) (w₀ : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1))
    (hw₀ : modPt δ T T' p w = some w₀) (τ : Option ((M p).Cls D.R.rS)) (O : Set (LsDatumB.MatP D p)) :
    fL M δ T T' p w τ O = (if O = x0L M δ T T' p w ∧ τ = LocModel.thTriv M p then 1 else 0) ∧
      gL M δ T T' p w τ O = (if O = x0L M δ T T' p w ∧ τ = LocModel.thTriv M p then 1 else 0) := by
  set H := monoW T T' w p (hA p) hg
  have hint := orb_int T T' w p (hA p) hg w₀ hw₀

  have hcls : ∀ O, IsLCls M δ T T' p w O → O = x0L M δ T T' p w := by
    rintro O ⟨Y, hYi, ⟨w₀', hw₀', xy, hxy⟩, rfl⟩
    rw [hw₀] at hw₀'
    cases hw₀'
    obtain ⟨h1, h2⟩ := hint xy.1 xy.2 (by rw [← hxy]; exact hYi)
    exact kkOrb_eq p (isLoU_of (Formalism.MainNotions.LocalModelPeriodLattices.isLowUni_uLow _)) h1
      (isUpU_of (Formalism.MainNotions.LocalModelPeriodLattices.isUpUni_uUp _ _)) h2 hxy
  have hx0 : IsLCls M δ T T' p w (x0L M δ T T' p w) :=
    ⟨modMat δ T T' p w, H.int, ⟨w₀, hw₀, (0, 0), by rw [uLow_zero, uUp_zero, Matrix.one_mul, Matrix.mul_one]⟩, rfl⟩

  obtain ⟨hY0i, ⟨w₀', hw₀', xy0, hxy0⟩, hO0⟩ : IntP M p (repL M δ T T' p w (x0L M δ T T' p w)) ∧
      InOrbP δ T T' p w (repL M δ T T' p w (x0L M δ T T' p w)) ∧
      x0L M δ T T' p w = kkOrb M p (repL M δ T T' p w (x0L M δ T T' p w)) := by
    have := hx0.choose_spec
    unfold repL
    rw [dif_pos hx0]
    exact this
  rw [hw₀] at hw₀'
  cases hw₀'
  set Y0 := repL M δ T T' p w (x0L M δ T T' p w) with hY0
  have hsD : (D.s.atP p).split = none := LocModel.split_none_of_agree (hA p) hg.1
  have hd : dfac M δ T T' p w = 1 := by unfold dfac; rw [hsD]

  have hex : ∃ xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN w₀ → (D.s.atP p).Ep),
      Y0 = Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp w₀ xy.2 := ⟨xy0, hxy0⟩
  have hph : phL M δ T T' p w Y0 = 1 := by
    unfold phL
    rw [hw₀]
    simp only
    rw [dif_pos hex, hd, one_mul]
    obtain ⟨h1, h2⟩ := hint _ _ (by rw [← hex.choose_spec]; exact hY0i)
    apply hψ
    refine (M p).R.add_mem ?_ ?_
    · unfold Loc.simpleLow
      exact (M p).R.sum_mem fun a _ => (M p).R.sum_mem fun b _ => by
        split_ifs
        · exact h1 a b
        · exact (M p).R.zero_mem
    · unfold Loc.simpleUp
      exact (M p).R.sum_mem fun a _ => (M p).R.sum_mem fun b _ => by
        split_ifs
        · exact h2 a b
        · exact (M p).R.zero_mem

  have hOK := (hA p).1
  haveI := hOK.haar.sf
  have hwt : wtL M δ T T' p w Y0 = 1 := by
    unfold wtL
    rw [hw₀]
    simp only
    have hset : {xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN w₀ → (D.s.atP p).Ep) |
        Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp w₀ xy.2 ∈ kkOrb M p Y0} =
        (Set.univ.pi fun _ => ((M p).R : Set (D.s.atP p).Ep)) ×ˢ
          (Set.univ.pi fun _ => ((M p).R : Set (D.s.atP p).Ep)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi, SetLike.mem_coe]
      rw [← hO0]
      constructor
      · rintro ⟨l, ρ, hl, hρ, he⟩
        have hYint : ∀ i j, (Loc.uLow x * modMat δ T T' p w * Loc.uUp w₀ y) i j ∈ (M p).R := by
          rw [he]; exact int_mul _ (int_mul _ hl.2.2 H.int) hρ.2.2
        obtain ⟨h1, h2⟩ := hint x y hYint
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have := h1 i.1.1 i.1.2
          simp only [Loc.uLow, if_neg (ne_of_gt i.2), dif_pos i.2] at this
          exact this
        · have := h2 i.1.1 i.1.2
          simp only [Loc.uUp, if_neg (ne_of_lt i.2.1), dif_pos i.2] at this
          exact this
      · rintro ⟨hx, hy⟩
        have hL := isLoU_of (Formalism.MainNotions.LocalModelPeriodLattices.isLowUni_uLow x)
        have hN := isUpU_of (Formalism.MainNotions.LocalModelPeriodLattices.isUpUni_uUp w₀ y)
        refine ⟨Loc.uLow x, Loc.uUp w₀ y, ⟨hL.1, hL.2, fun a b => ?_⟩, ⟨hN.1, hN.2, fun a b => ?_⟩, rfl⟩
        · unfold Loc.uLow
          split_ifs
          · exact (M p).R.one_mem
          · exact hx _
          · exact (M p).R.zero_mem
        · unfold Loc.uUp
          split_ifs
          · exact (M p).R.one_mem
          · exact hy _
          · exact (M p).R.zero_mem
    rw [hset, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    simp [hOK.haar.volR]

  have hth : thL M δ T T' p w Y0 = some (LocModel.trivCls (M p) D.R.rS) := by
    obtain ⟨h1, h2⟩ := hint _ _ (by rw [← hxy0]; exact hY0i)
    have hL := isLoU_of (Formalism.MainNotions.LocalModelPeriodLattices.isLowUni_uLow xy0.1)
    have hN := isUpU_of (Formalism.MainNotions.LocalModelPeriodLattices.isUpUni_uUp w₀ xy0.2)
    unfold thL
    apply clsOf_triv
    have e : Y0 + (Matrix.of fun a b => if a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS then
        cornerSh δ T T' p w else 0) =
        Loc.uLow xy0.1 * (modMat δ T T' p w + cornerM p (cornerSh δ T T' p w)) * Loc.uUp w₀ xy0.2 := by
      rw [Matrix.mul_add, Matrix.add_mul, loU_corner p _ hL hN, ← hxy0]
      rfl
    rw [e]
    exact isGL_mul _ (isGL_mul _ (isGL_of_det_one _ h1 (det_loU hL)) (shift_isGL T T' w p (hA p) hg))
      (isGL_of_det_one _ h2 (det_upU hN))

  have hnIso : ∀ τ : Option ((M p).Cls D.R.rS),
      (nIsoO M p τ (some (LocModel.trivCls (M p) D.R.rS)) : ℂ) = if τ = LocModel.thTriv M p then 1 else 0 := by
    intro τ
    cases τ with
    | none => simp [nIsoO, LocModel.thTriv]
    | some c =>
      simp only [nIsoO, LocModel.thTriv, Option.some.injEq]
      haveI hT : Subsingleton ((M p).Cok (Quotient.out (LocModel.trivCls (M p) D.R.rS))) :=
        (LocModel.sub_iff_triv (M p) _).2 (Quotient.out_eq (s := (M p).isoSetoid D.R.rS) _)
      by_cases hc : c = LocModel.trivCls (M p) D.R.rS
      · rw [if_pos hc, hc, LocModel.nIso_self_eq_one (M p) _ hT, Nat.cast_one]
      · rw [if_neg hc, Nat.cast_eq_zero]
        unfold Loc.Model.nIso
        rw [Nat.card_eq_zero]
        refine Or.inl ⟨fun φ => hc ?_⟩
        haveI : Subsingleton ((M p).Cok (Quotient.out c)) := φ.1.injective.subsingleton
        exact (Quotient.out_eq (s := (M p).isoSetoid D.R.rS) c).symm.trans
          ((LocModel.sub_iff_triv (M p) (Quotient.out c)).1 this)
  by_cases hO : O = x0L M δ T T' p w
  · subst hO
    constructor
    · unfold fL
      rw [if_pos hx0, hph, hwt, hth, hnIso]
      by_cases hτ : τ = LocModel.thTriv M p <;> simp [hτ]
    · unfold gL
      by_cases hτ : τ = LocModel.thTriv M p
      · rw [if_pos ⟨hx0, by rw [hth, hτ]; rfl⟩, hph, hwt, if_pos ⟨rfl, hτ⟩]; simp
      · rw [if_neg (fun h => hτ (by rw [← h.2, hth]; rfl)), if_neg (fun h => hτ h.2)]
  · have hn : ¬ IsLCls M δ T T' p w O := fun h => hO (hcls O h)
    constructor
    · unfold fL; rw [if_neg hn, if_neg (fun h => hO h.1)]
    · unfold gL; rw [if_neg (fun h => hn h.1), if_neg (fun h => hO h.1)]
end Main
end Formalism.L2.SG.Pf.LocUnramB
end
end
section
noncomputable section
namespace Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
theorem locUnram_triv (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word) :
    LocUnram M δ u u' (LocModel.thTriv M) := by
  intro w _
  have hall := LocModel.good_cofinite δ M hA (w.1.map Prod.fst).toFinset
  rw [Filter.eventually_cofinite] at hall
  refine ⟨hall.toFinset, fun p hp => ?_⟩
  have hg : Good δ M w p := not_not.1 (fun h => hp (hall.mem_toFinset.2 h))
  obtain ⟨hψ, w₀, hw₀, -⟩ := LocModel.good_place (D.mem u).A.T (D.mem u').A.T w p (hA p) hg.1 hg.2.1.1 hg.2.1.2
    hg.2.2.1 fun b hb k hk => hg.2.2.2 b.1 (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩)) k hk
  exact ⟨LocModel.autP_thTriv M p, fun τ O => local_unram _ _ w p hA hg hψ w₀ hw₀ τ O⟩
end Main
end Formalism.L2.SG.Pf.LocUnramB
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
theorem solution {D : Formalism.BasicNotions.D7} {δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp}
    {M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Formalism.MainNotions.S.LocalSplitGroups.Agree δ M p) (u u' : D.what₂.Word) :
    Formalism.L2.SG.LsDatumB.LocUnram M δ u u' (LocModel.thTriv M) := by
  exact LocUnramB.locUnram_triv hA u u'
