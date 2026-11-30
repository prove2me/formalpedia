-- Prove2me | solution 1 for PI.WGL.liftMod_asm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:25:40.989371+00:00
-- url     : https://prove2.me/submissions/df26f22f-4b2d-4ee2-8e16-8dd4605266fe

import Definitions.hex_17.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftDefs
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_88.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftAsm
import Theorems.hex_24.hex_64.Thm_PI_WGL_lm_natW_anti
import Theorems.hex_e2.hex_0f.Thm_PI_WGL_lm_fockF_zsmul
import Theorems.hex_43.hex_37.Thm_PI_WGL_lm_fockF_finsum
import Theorems.hex_52.hex_3a.Thm_PI_WGL_lm_applyWord_sub_smul
import Theorems.hex_f1.hex_a4.Thm_PI_WGL_lm_isWH_map
import Theorems.hex_a5.hex_e5.Thm_PI_WGL_lm_last_of_row
import Theorems.hex_a2.hex_b5.Thm_PI_WGL_lm_liftWt_last
import Theorems.hex_e0.hex_ef.Thm_PI_WGL_lm_liftWt_inj
import Theorems.hex_cb.hex_5d.Thm_PI_WGL_lm_map_xi
import Theorems.hex_28.hex_a6.Thm_PI_WGL_lm_map_ext
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_9e.hex_59.Thm_Formalism_GradedWeylDivisibility_fockWeightOrth
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable
import Theorems.hex_12.hex_e4.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpan
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_72.hex_e7.Thm_Formalism_UG_P_wlocal_map_applyWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial
namespace PI.WGL
theorem _root_.solution (hZ : CapelliZ) (hV : ZScalarVanish) (hN : Numbers) (hX : XiFacts)
    (equivariant_divisibility : EqvDiv) (equivariant_partial_weight : EqvRowWt) (hdecP : Decomp) (hZC : ZComm) (hFD : FockDetect)
    (tuple_decomposition_formula : TupleCore) : LiftMod := by
  intro n N h lam sg hI io0 hE hx _hW
  obtain ⟨Z, -, hZa⟩ := hZ n N h lam sg hI
  have hc0 : ((cBr h lam sg : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hN n N h lam sg hI).1
  set c : ℂ := ((cBr h lam sg : ℤ) : ℂ) with hc
  have hxi0 : xi ℂ h lam sg ≠ 0 := (hX n N h lam sg hI).1
  have hext : extremal ℂ n sg ∈ nablaSq ℂ n sg := hwMem ℂ n n le_rfl sg.natW (lm_natW_anti sg)
  obtain ⟨hZmem, hZdiv, hZwt⟩ := hZC n N h lam Z
    (fun mu hmu φ hφ => ⟨_, hZa mu hmu φ hφ⟩)
  have hZio : ∀ s ∈ nablaSq ℂ n sg, Z (io0 s) = c • io0 s := fun s hs => hZa sg hI io0 hE s hs
  have hO : ∀ o ∈ OtherPart h lam sg, Z o = 0 := by
    intro o ho
    have hle : OtherPart h lam sg ≤ LinearMap.ker Z := by
      unfold OtherPart
      refine iSup_le fun mu => iSup_le fun hmu => iSup_le fun hne => iSup_le fun hw =>
        iSup_le fun φ => iSup_le fun hφ => ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [LinearMap.mem_ker, hZa mu hmu φ hφ t ht, hV n N h lam sg mu hI hmu hne hw, Int.cast_zero,
        zero_smul]
    exact hle ho
  have hdec := hdecP n N h lam sg hI io0 hE (by rw [hx]; exact hxi0)
  have hcrit : ∀ f ∈ nablaSq ℂ N lam, IsWeightedHomogeneous (lastW N) f (dLast lam sg) →
      ∀ s ∈ nablaSq ℂ n sg, Z f = c • io0 s → f - io0 s ∈ OtherPart h lam sg := by
    intro f hf hfl s _ hZf
    obtain ⟨u, hu, ho⟩ := hdec f hf hfl
    have h1 : Z f = c • io0 u := by
      have := hO _ ho
      rw [map_sub, hZio u hu, sub_eq_zero] at this
      exact this
    have h2 : io0 u = io0 s := by
      rw [h1] at hZf
      exact smul_right_injective _ hc0 hZf
    rwa [← h2]
  have hZim : ∀ f ∈ nablaSq ℂ N lam, IsWeightedHomogeneous (lastW N) f (dLast lam sg) →
      ∃ u ∈ nablaSq ℂ n sg, Z f = io0 u := by
    intro f hf hfl
    obtain ⟨u, hu, ho⟩ := hdec f hf hfl
    refine ⟨c • u, Submodule.smul_mem _ _ hu, ?_⟩
    have := hO _ ho
    rw [map_sub, hZio u hu, sub_eq_zero] at this
    rw [this, map_smul]
  have hIoW : ∀ w : List (Fin n × Fin n × ℕ), OffDiag w → ∀ s ∈ nablaSq ℂ n sg,
      applyWord ℂ w s ∈ nablaSq ℂ n sg ∧
        io0 (applyWord ℂ w s) = applyWord ℂ (liftWord h w) (io0 s) := by
    intro w
    induction w with
    | nil => intro _ s hs; exact ⟨hs, rfl⟩
    | cons x w ih =>
      intro hw s hs
      have hw' : OffDiag w := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      obtain ⟨h1, h2⟩ := ih hw' s hs
      refine ⟨rowDivStable ℂ n n sg.natW x.1 x.2.1 x.2.2 _ h1, ?_⟩
      show io0 (rowDiv ℂ x.1 x.2.1 x.2.2 (applyWord ℂ w s)) =
        rowDiv ℂ (eRow h x.1) (eRow h x.2.1) x.2.2 (applyWord ℂ (liftWord h w) (io0 s))
      rw [equivariant_divisibility n N h sg lam io0 hE x.1 x.2.1 (hw x (by simp)) x.2.2 _ h1, h2]
  have hZW : ∀ w : List (Fin n × Fin n × ℕ), OffDiag w → ∀ f ∈ nablaSq ℂ N lam,
      applyWord ℂ (liftWord h w) f ∈ nablaSq ℂ N lam ∧
        Z (applyWord ℂ (liftWord h w) f) = applyWord ℂ (liftWord h w) (Z f) := by
    intro w
    induction w with
    | nil => intro _ f hf; exact ⟨hf, rfl⟩
    | cons x w ih =>
      intro hw f hf
      have hw' : OffDiag w := fun y hy => hw y (List.mem_cons_of_mem _ hy)
      obtain ⟨h1, h2⟩ := ih hw' f hf
      refine ⟨rowDivStable ℂ N N lam.natW _ _ x.2.2 _ h1, ?_⟩
      show Z (rowDiv ℂ (eRow h x.1) (eRow h x.2.1) x.2.2 (applyWord ℂ (liftWord h w) f)) =
        rowDiv ℂ (eRow h x.1) (eRow h x.2.1) x.2.2 (applyWord ℂ (liftWord h w) (Z f))
      rw [hZdiv x.1 x.2.1 (hw x (by simp)) x.2.2 _ h1, h2]
  have hgen : ∀ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n) (I : ∀ k, Fin (sz k) → Fin n),
      shapeDeg sz = sg.natW → ∃ m ∈ nablaSq ℤ N lam,
        map (Int.castRingHom ℂ) m - io0 (map (Int.castRingHom ℂ) (bideterminant ℤ sz hsz I)) ∈
          OtherPart h lam sg := by
    intro K sz hsz I hsh
    obtain ⟨M, hM1, hM2, hM3, J0, hJ0c, -, hJ0m⟩ := tuple_decomposition_formula n N h lam sg hI K sz hsz hsh
    have hbm : ∀ J, map (Int.castRingHom ℂ) (bideterminant ℤ sz hsz J) ∈ nablaSq ℂ n sg := by
      intro J
      have := bidetMem ℤ n n K sz hsz J
      rw [hsh] at this
      exact dualWeylMap ℤ ℂ (Int.castRingHom ℂ) n n sg.natW _ this
    have hMm : ∀ J, map (Int.castRingHom ℂ) (M J) ∈ nablaSq ℂ N lam := fun J =>
      dualWeylMap ℤ ℂ (Int.castRingHom ℂ) N N lam.natW _ (hM1 J).1
    have hMl : ∀ J, IsWeightedHomogeneous (lastW N) (map (Int.castRingHom ℂ) (M J)) (dLast lam sg) := by
      intro J
      have := lm_last_of_row (N := N) (by omega) _ _ (lm_isWH_map _ _ _ (hM1 J).2.1)
      rwa [lm_liftWt_last] at this
    have hxiW : IsWeightedHomogeneous (rowW N N) (xi ℂ h lam sg) (liftWt h lam sg sg.natW) := by
      have := lm_isWH_map _ _ _ (hM1 J0).2.1
      rwa [hJ0m, lm_map_xi, hJ0c] at this

    set Δ : (∀ k, Fin (sz k) → Fin n) → MvPolynomial (Fin N × Fin N) ℂ := fun J =>
      Z (map (Int.castRingHom ℂ) (M J)) - c • io0 (map (Int.castRingHom ℂ) (bideterminant ℤ sz hsz J)) with hΔ
    have hΔim : ∀ J, ∃ u ∈ nablaSq ℂ n sg, Δ J = io0 u := by
      intro J
      obtain ⟨u, hu, hZu⟩ := hZim _ (hMm J) (hMl J)
      refine ⟨u - c • map (Int.castRingHom ℂ) (bideterminant ℤ sz hsz J),
        Submodule.sub_mem _ hu (Submodule.smul_mem _ _ (hbm J)), ?_⟩
      simp only [hΔ]
      rw [map_sub, map_smul, hZu]
    have hΔorth : ∀ J, Formalism.REAL.fockF (Δ J) (xi ℂ h lam sg) = 0 := by
      intro J
      by_cases hJ : tupCnt J = sg.natW
      · obtain ⟨ε, hb, hm⟩ := hM3 J hJ
        have h0 : Δ J = 0 := by
          simp only [hΔ, hb, hm, map_zsmul, lm_map_xi, lm_map_ext]
          rw [← hx, hZio _ hext, smul_comm c ε, sub_self]
        rw [h0]
        simp [Formalism.REAL.fockF]
      · have hw1 : IsWeightedHomogeneous (rowW N N) (Δ J) (liftWt h lam sg (tupCnt J)) := by
          have a1 := hZwt _ _ (hMm J) (lm_isWH_map _ _ _ (hM1 J).2.1)
          have a2 := equivariant_partial_weight n N h lam sg hI io0 hE (tupCnt J) _ (hbm J)
            (lm_isWH_map _ _ _ (hM1 J).2.2)
          have := Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr a1)
            (Submodule.smul_mem _ c ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr a2))
          exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp this
        exact fockWeightOrth _ _ (rowW N N) _ _ _ _
          (fun he => hJ (lm_liftWt_inj h lam sg he)) hw1 hxiW
    obtain ⟨u, hu, hΔu⟩ := hΔim I
    have hzero : io0 u = 0 := by
      refine hFD n N h lam sg hI io0 hE hx u hu ?_
      intro w hw
      obtain ⟨d, hd1, hd2⟩ := hM2 I w hw
      rw [← hΔu]
      have e1 : applyWord ℂ (liftWord h w) (Z (map (Int.castRingHom ℂ) (M I))) =
          d.sum fun J k => k • Z (map (Int.castRingHom ℂ) (M J)) := by
        rw [← (hZW w hw _ (hMm I)).2, ← Formalism.UG.P.wlocal_map_applyWord, hd2, Finsupp.sum, Finsupp.sum,
          map_sum, map_sum]
        simp only [map_zsmul]
      have e2 : applyWord ℂ (liftWord h w) (io0 (map (Int.castRingHom ℂ) (bideterminant ℤ sz hsz I))) =
          d.sum fun J k => k • io0 (map (Int.castRingHom ℂ) (bideterminant ℤ sz hsz J)) := by
        rw [← (hIoW w hw _ (hbm I)).2, ← Formalism.UG.P.wlocal_map_applyWord, hd1, Finsupp.sum, Finsupp.sum,
          map_sum, map_sum]
        simp only [map_zsmul]
      have e3 : applyWord ℂ (liftWord h w) (Δ I) = ∑ J ∈ d.support, d J • Δ J := by
        simp only [hΔ]
        rw [lm_applyWord_sub_smul, e1, e2, Finsupp.sum, Finsupp.sum, Finset.smul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [smul_sub, smul_comm c (d J)]
      rw [e3]
      refine lm_fockF_finsum _ _ _ fun J _ => ?_
      rw [lm_fockF_zsmul, hΔorth J, mul_zero]
    refine ⟨M I, (hM1 I).1, hcrit _ (hMm I) (hMl I) _ (hbm I) ?_⟩
    have : Δ I = 0 := by rw [hΔu, hzero]
    rw [hΔ] at this
    exact sub_eq_zero.mp this
  intro s hs
  have hs' : s ∈ Submodule.span ℤ {f | ∃ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ n)
      (I : ∀ k, Fin (sz k) → Fin n), shapeDeg sz = sg.natW ∧ f = bideterminant ℤ sz hsz I} := by
    rw [← standardMonomialSpan n n sg.natW (lm_natW_anti sg)]
    exact hs
  clear hs
  induction hs' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, sz, hsz, I, hsh, rfl⟩ := hx
    exact hgen K sz hsz I hsh
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, hm1, h1⟩ := hx
    obtain ⟨m2, hm2, h2⟩ := hy
    refine ⟨m1 + m2, Submodule.add_mem _ hm1 hm2, ?_⟩
    rw [map_add, map_add, map_add]
    convert Submodule.add_mem _ h1 h2 using 1
    abel
  | smul a x _ hx =>
    obtain ⟨m, hm, h1⟩ := hx
    refine ⟨a • m, Submodule.smul_mem _ a hm, ?_⟩
    rw [map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
    exact zsmul_mem h1 a
end PI.WGL
