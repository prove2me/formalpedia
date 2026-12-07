-- Prove2me | solution 2 for GlobalTheory.LocOver.SameDC.same_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:21.167981+00:00
-- url     : https://prove2.me/submissions/2f8611f0-e8b1-40cc-8def-70a071dc3f39

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
import Theorems.hex_10.hex_12.Thm_GlobalTheory_LocOver_SameDC_unitary_mul
import Theorems.hex_42.hex_34.Thm_GlobalTheory_LocOver_SameDC_unitary_inv
import Theorems.hex_5b.hex_d8.Thm_GlobalTheory_LocOver_SameDC_X_comp
import Theorems.hex_ef.hex_e3.Thm_GlobalTheory_LocOver_SameDC_good_perp
import Theorems.hex_95.hex_a6.Thm_GlobalTheory_LocOver_SameDC_good_inv
import Theorems.hex_49.hex_2a.Thm_GlobalTheory_LocOver_SameDC_good_of_NU
import Theorems.hex_00.hex_c7.Thm_GlobalTheory_LocOver_SameDC_NU_conj
import Theorems.hex_9f.hex_a3.Thm_GlobalTheory_LocOver_SameDC_N_map_X
import Theorems.hex_de.hex_16.Thm_GlobalTheory_LocOver_SameDC_perp_map_iff
import Theorems.hex_67.hex_24.Thm_GlobalTheory_LocOver_SameDC_mkW_eq
import Theorems.hex_c4.hex_ea.Thm_GlobalTheory_LocOver_SameDC_Lset_img
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_LocOver_SameDC_cong_img
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_LocOver_SameDC_iota_char
import Theorems.hex_58.hex_9d.Thm_GlobalTheory_LocOver_SameDC_tri_map
import Theorems.hex_7a.hex_24.Thm_GlobalTheory_LocOver_SameDC_tri_trans
import Theorems.hex_05.hex_83.Thm_GlobalTheory_LocOver_SameDC_isTerm_move
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_HL_CoordInnerSnd_X_le_perp
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_HL_CoordInnerSnd_mkW_eq
import Theorems.hex_4e.hex_68.Thm_GlobalTheory_HL_CoordTerm_X_le_perp
import Theorems.hex_74.hex_d3.Thm_GlobalTheory_HL_CoordTerm_mkW_eq
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_HL_FrameOnto_unipotent_onto
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_LocOver_TermLat_datum_of_lattice
import Theorems.hex_a7.hex_ab.Thm_GlobalTheory_LocOver_TermOver_img_mul
import Theorems.hex_3f.hex_9d.Thm_GlobalTheory_LocOver_TermOver_mem_img
import Theorems.hex_36.hex_6d.Thm_GlobalTheory_LocOver_UnipOnto_X_le_perp
import Theorems.hex_b5.hex_92.Thm_GlobalTheory_LocOver_UnipOnto_unipotent_onto
import Theorems.hex_41.hex_7f.Thm_GlobalTheory_StdLatInner_mkW_eq
import Theorems.hex_3d.hex_e9.Thm_GlobalTheory_T_exists_datum_of_two_congruent_frames


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.SameDC
namespace GlobalTheory.LocOver.SameDC
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → ∀ (t₁ t₂ : Term V M r), H.IsTerm t₁ → H.IsTerm t₂ → t₂.abelian₂ = t₁.abelian₂ → t₂.T = t₁.T → t₂.T' = t₁.T' → ∀ n ∈ NU H t₁.f, ∀ m ∈ NU H t₁.f', img (n * m) t₁.abelian₂ = t₁.abelian₂ → Tri E t₁.f t₂.f → Tri E (fun b => (n * m) (t₁.f' b)) t₂.f' → (M.split ≠ none → ∀ x' ∈ t₁.abelian₂, ∀ x ∈ t₁.abelian₂, x' ∈ H.perp (H.X t₁.f') → x ∈ H.perp (H.X t₁.f) → (Cong H t₁.abelian₂ t₁.f t₁.f' (x - x') ↔ Cong H t₁.abelian₂ t₂.f t₂.f' (x - (n * m) x'))) → ∀ d : Datum P, Over P d t₁ → Over P d t₂ := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hk hP t₁ t₂ ht₁ ht₂ hΛ hT hT' n hn m hm hnm htri htri'
    hcong d hov
  obtain ⟨g, hg, d', hdd', hT1, hT1', ⟨n₁, hn₁, hf₁, hΛ₁⟩, ⟨n₁', hn₁', hf₁', hΛ₁'⟩, hsp⟩ := hov
  have hAT : P.A.T ≠ 0 := hP.2.2.2.2.2.2.2.1
  have hBT : P.B.T ≠ 0 := hP.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hNA, hTA, hOA⟩ := UnipOnto.unipotent_onto M hM H r P.A hAT
  obtain ⟨hNB, hTB, hOB⟩ := UnipOnto.unipotent_onto M hM H r P.B hBT
  have hXA := UnipOnto.X_le_perp P.A
  have hXB := UnipOnto.X_le_perp P.B
  have ef₁ : (fun b => g (t₁.f b)) = fun b => n₁ (P.A.f b) := hf₁
  have ef₁' : (fun b => g (t₁.f' b)) = fun b => n₁' (P.B.f b) := hf₁'
  have hXA1 : H.X P.A.f = (H.X t₁.f).map (g : V →ₗ[E] V) := by
    rw [← X_comp, ef₁, N_map_X H hM P.A hAT hn₁]
  have hXB1 : H.X P.B.f = (H.X t₁.f').map (g : V →ₗ[E] V) := by
    rw [← X_comp, ef₁', N_map_X H hM P.B hBT hn₁']

  have ha : g * n * g⁻¹ ∈ NU H (fun b => n₁ (P.A.f b)) := by
    rw [← ef₁]; exact NU_conj H hg hn
  have hb : g * m * g⁻¹ ∈ NU H (fun b => n₁' (P.B.f b)) := by
    rw [← ef₁']; exact NU_conj H hg hm
  have gA : Good H (H.X P.A.f) (g * n * g⁻¹) := by
    have := good_of_NU H ha; rwa [N_map_X H hM P.A hAT hn₁] at this
  have gB : Good H (H.X P.B.f) (g * m * g⁻¹) := by
    have := good_of_NU H hb; rwa [N_map_X H hM P.B hBT hn₁'] at this
  have gA' : Good H (H.X P.A.f) (g * n⁻¹ * g⁻¹) := by
    have := good_inv H hXA gA
    rwa [show (g * n * g⁻¹)⁻¹ = g * n⁻¹ * g⁻¹ by group] at this
  have gB' := good_inv H hXB gB

  have hn₁u : IsUnitary H n₁ := ((hNA n₁).1 hn₁).1
  have hn₁u' : IsUnitary H n₁' := ((hNB n₁').1 hn₁').1
  have hc : n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹ ∈ NU H P.A.f := by
    have := NU_conj H (unitary_inv H hn₁u) ha
    have e : (fun b => n₁⁻¹ (n₁ (P.A.f b))) = P.A.f := by
      funext b; exact n₁.symm_apply_apply _
    rwa [e] at this
  have hd : n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹ ∈ NU H P.B.f := by
    have := NU_conj H (unitary_inv H hn₁u') hb
    have e : (fun b => n₁'⁻¹ (n₁' (P.B.f b))) = P.B.f := by
      funext b; exact n₁'.symm_apply_apply _
    rwa [e] at this
  have hn₂ : n₁ * (n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹)⁻¹ ∈ P.A.N :=
    P.A.N.mul_mem hn₁ (P.A.N.inv_mem ((hNA _).2 hc))
  have hn₂' : n₁' * (n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹) ∈ P.B.N :=
    P.B.N.mul_mem hn₁' ((hNB _).2 hd)
  have hTri1 : Tri E P.A.f (fun b => (g * n⁻¹) (t₁.f b)) := by
    have := hTA _ hn₂
    have e : (fun b => (n₁ * (n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹)⁻¹) (P.A.f b)) =
        fun b => (g * n⁻¹) (t₁.f b) := by
      funext b
      rw [show n₁ * (n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹)⁻¹ = g * n⁻¹ * g⁻¹ * n₁ by group]
      change (g * n⁻¹ * g⁻¹) (n₁ (P.A.f b)) = _
      rw [← congrFun ef₁ b]
      change g (n⁻¹ (g.symm (g (t₁.f b)))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    rwa [e] at this
  have hTri2 : Tri E P.B.f (fun b => (g * m) (t₁.f' b)) := by
    have := hTB _ hn₂'
    have e : (fun b => (n₁' * (n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹)) (P.B.f b)) =
        fun b => (g * m) (t₁.f' b) := by
      funext b
      rw [show n₁' * (n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹) = g * m * g⁻¹ * n₁' by group]
      change (g * m * g⁻¹) (n₁' (P.B.f b)) = _
      rw [← congrFun ef₁' b]
      change g (m (g.symm (g (t₁.f' b)))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    rwa [e] at this
  have hTriA : Tri E P.A.f (fun b => (g * n⁻¹) (t₂.f b)) := tri_trans hTri1 (tri_map (g * n⁻¹) htri)
  have hTriB : Tri E P.B.f (fun b => (g * n⁻¹) (t₂.f' b)) := by
    refine tri_trans hTri2 ?_
    have := tri_map (g * n⁻¹) htri'
    have e : (fun b => (g * n⁻¹) ((n * m) (t₁.f' b))) = fun b => (g * m) (t₁.f' b) := by
      funext b
      rw [← LinearEquiv.mul_apply (g * n⁻¹), show g * n⁻¹ * (n * m) = g * m by group]
    rwa [e] at this

  have hg₂ : IsUnitary H (g * n⁻¹) := unitary_mul H hg (unitary_inv H hn.1)
  have htt : H.IsTerm (move (g * n⁻¹) t₂) := isTerm_move H hg₂ ht₂
  obtain ⟨d'', hd''⟩ := GlobalTheory.T.exists_datum_of_two_congruent_frames M hM H r P (move (g * n⁻¹) t₂) htt
    (by change t₂.T = P.A.T; rw [hT]; exact hT1) (by change t₂.T' = P.B.T; rw [hT']; exact hT1')
    hTriA hTriB

  have hlamA : img (g * n⁻¹) t₂.abelian₂ = img (g * n⁻¹ * g⁻¹) (img g t₁.abelian₂) := by
    rw [hΛ, ← TermOver.img_mul]; congr 1; group
  have hnm' : img n⁻¹ t₁.abelian₂ = img m t₁.abelian₂ := by
    conv_lhs => rw [← hnm]
    rw [← TermOver.img_mul]; congr 1; group
  have hlamM : img (g * n⁻¹) t₂.abelian₂ = img (g * m) t₁.abelian₂ := by
    rw [hΛ, TermOver.img_mul, hnm', ← TermOver.img_mul]
  have hlamB : img (g * n⁻¹) t₂.abelian₂ = img (g * m * g⁻¹) (img g t₁.abelian₂) := by
    rw [hlamM, ← TermOver.img_mul]; congr 1; group

  obtain ⟨n₃, hn₃m, hn₃⟩ := hOA _ hTriA
  obtain ⟨n₃', hn₃m', hn₃'⟩ := hOB _ hTriB
  have hXA2 : H.X P.A.f = (H.X t₂.f).map ((g * n⁻¹ : V ≃ₗ[E] V) : V →ₗ[E] V) := by
    rw [← X_comp, hn₃, N_map_X H hM P.A hAT hn₃m]
  have hXB2 : H.X P.B.f = (H.X t₂.f').map ((g * n⁻¹ : V ≃ₗ[E] V) : V →ₗ[E] V) := by
    rw [← X_comp, hn₃', N_map_X H hM P.B hBT hn₃m']

  have hLA : H.Lset (move (g * n⁻¹) t₂).abelian₂ P.A.f = H.Lset (move g t₁).abelian₂ P.A.f := by
    change H.Lset (img (g * n⁻¹) t₂.abelian₂) P.A.f = H.Lset (img g t₁.abelian₂) P.A.f
    rw [hlamA]; exact Lset_img H hXA gA' _
  have hLB : H.Lset (move (g * n⁻¹) t₂).abelian₂ P.B.f = H.Lset (move g t₁).abelian₂ P.B.f := by
    change H.Lset (img (g * n⁻¹) t₂.abelian₂) P.B.f = H.Lset (img g t₁.abelian₂) P.B.f
    rw [hlamB]; exact Lset_img H hXB gB _

  have hio : ∀ gs, M.split = some gs →
      H.iotaGraph gs ⟨(move (g * n⁻¹) t₂).abelian₂, P.A.f, P.B.f, (move (g * n⁻¹) t₂).T,
        (move (g * n⁻¹) t₂).T'⟩ =
      H.iotaGraph gs ⟨(move g t₁).abelian₂, P.A.f, P.B.f, (move g t₁).T, (move g t₁).T'⟩ := by
    intro gs hs
    have hc := hcong (by rw [hs]; exact Option.some_ne_none _)
    ext p
    rw [iota_char H gs hs _ _ hXA hXB, iota_char H gs hs _ _ hXA hXB]
    constructor
    · rintro ⟨y', y, hy', hy, hC, rfl⟩
      obtain ⟨x, hx, hyx⟩ := (TermOver.mem_img (g * n⁻¹) t₂.abelian₂ _).1 hy
      have hy'' : (y' : V) ∈ img (g * m) t₁.abelian₂ := by rw [← hlamM]; exact hy'
      obtain ⟨x', hx', hyx'⟩ := (TermOver.mem_img (g * m) t₁.abelian₂ _).1 hy''
      rw [hΛ] at hx
      have hgx : g x = (g * n * g⁻¹) y := by
        rw [← hyx, ← LinearEquiv.mul_apply, show g * n * g⁻¹ * (g * n⁻¹) = g by group]
      have hgx' : g x' = (g * m * g⁻¹)⁻¹ y' := by
        rw [← hyx', ← LinearEquiv.mul_apply, show (g * m * g⁻¹)⁻¹ * (g * m) = g by group]
      have hxp : x ∈ H.perp (H.X t₁.f) := by
        rw [← perp_map_iff H hg, ← hXA1, hgx]; exact good_perp H hXA gA _ y.2
      have hxp' : x' ∈ H.perp (H.X t₁.f') := by
        rw [← perp_map_iff H hg, ← hXB1, hgx']; exact good_perp H hXB gB' _ y'.2
      have e1 : (y : V) - y' = (g * n⁻¹) (x - (n * m) x') := by
        rw [map_sub, hyx, ← hyx', ← LinearEquiv.mul_apply (g * n⁻¹),
          show g * n⁻¹ * (n * m) = g * m by group]
      change Cong H (img (g * n⁻¹) t₂.abelian₂) P.A.f P.B.f _ at hC
      rw [e1, cong_img H (g * n⁻¹) hXA2 hXB2, hΛ] at hC
      have hC1 := (hc x' hx' x hx hxp' hxp).2 hC
      refine ⟨⟨g x', by rw [hXB1, perp_map_iff H hg]; exact hxp'⟩,
        ⟨g x, by rw [hXA1, perp_map_iff H hg]; exact hxp⟩,
        (TermOver.mem_img g _ _).2 ⟨x', hx', rfl⟩, (TermOver.mem_img g _ _).2 ⟨x, hx, rfl⟩, ?_, ?_⟩
      · change Cong H (img g t₁.abelian₂) P.A.f P.B.f (g x - g x')
        rw [← map_sub, cong_img H g hXA1 hXB1]; exact hC1
      · refine Prod.ext (mkW_eq H _ _ ?_) (mkW_eq H _ _ ?_)
        · change (y' : V) - g x' ∈ _
          rw [hgx', ← neg_sub]; exact Submodule.neg_mem _ (gB'.2 _ y'.2)
        · change (y : V) - g x ∈ _
          rw [hgx, ← neg_sub]; exact Submodule.neg_mem _ (gA.2 _ y.2)
    · rintro ⟨y', y, hy', hy, hC, rfl⟩
      obtain ⟨x, hx, hyx⟩ := (TermOver.mem_img g t₁.abelian₂ _).1 hy
      obtain ⟨x', hx', hyx'⟩ := (TermOver.mem_img g t₁.abelian₂ _).1 hy'
      have hxp : x ∈ H.perp (H.X t₁.f) := by
        rw [← perp_map_iff H hg, ← hXA1, hyx]; exact y.2
      have hxp' : x' ∈ H.perp (H.X t₁.f') := by
        rw [← perp_map_iff H hg, ← hXB1, hyx']; exact y'.2
      change Cong H (img g t₁.abelian₂) P.A.f P.B.f _ at hC
      rw [← hyx, ← hyx', ← map_sub, cong_img H g hXA1 hXB1] at hC
      have hC2 := (hc x' hx' x hx hxp' hxp).1 hC
      rw [← hΛ, ← cong_img H (g * n⁻¹) hXA2 hXB2] at hC2
      refine ⟨⟨(g * m * g⁻¹) y', good_perp H hXB gB _ y'.2⟩,
        ⟨(g * n⁻¹ * g⁻¹) y, good_perp H hXA gA' _ y.2⟩, ?_, ?_, ?_, ?_⟩
      · change _ ∈ img (g * n⁻¹) t₂.abelian₂
        rw [hlamM]
        exact (TermOver.mem_img _ _ _).2 ⟨x', hx', by
          change (g * m) x' = (g * m * g⁻¹) (y' : V)
          rw [← hyx', ← LinearEquiv.mul_apply, show g * m * g⁻¹ * g = g * m by group]⟩
      · change _ ∈ img (g * n⁻¹) t₂.abelian₂
        exact (TermOver.mem_img _ _ _).2 ⟨x, by rw [hΛ]; exact hx, by
          change (g * n⁻¹) x = (g * n⁻¹ * g⁻¹) (y : V)
          rw [← hyx, ← LinearEquiv.mul_apply, show g * n⁻¹ * g⁻¹ * g = g * n⁻¹ by group]⟩
      · change Cong H (img (g * n⁻¹) t₂.abelian₂) P.A.f P.B.f ((g * n⁻¹ * g⁻¹) y - (g * m * g⁻¹) y')
        have e : (g * n⁻¹ * g⁻¹) (y : V) - (g * m * g⁻¹) y' = (g * n⁻¹) (x - (n * m) x') := by
          rw [← hyx, ← hyx', map_sub, ← LinearEquiv.mul_apply (g * n⁻¹ * g⁻¹),
            ← LinearEquiv.mul_apply (g * m * g⁻¹), ← LinearEquiv.mul_apply (g * n⁻¹) (n * m),
            show g * n⁻¹ * g⁻¹ * g = g * n⁻¹ by group, show g * m * g⁻¹ * g = g * m by group,
            show g * n⁻¹ * (n * m) = g * m by group]
        rw [e]; exact hC2
      · refine Prod.ext (mkW_eq H _ _ ?_) (mkW_eq H _ _ ?_)
        · change (y' : V) - (g * m * g⁻¹) y' ∈ _
          rw [← neg_sub]; exact Submodule.neg_mem _ (gB.2 _ y'.2)
        · change (y : V) - (g * n⁻¹ * g⁻¹) y ∈ _
          rw [← neg_sub]; exact Submodule.neg_mem _ (gA'.2 _ y.2)
  have hdd : d'' = d' := (TermLat.datum_of_lattice M hM H r k P hk hP).2 d'' d' _ _ hd''
    ⟨hT1, hT1', ⟨n₁, hn₁, hf₁, hΛ₁⟩, ⟨n₁', hn₁', hf₁', hΛ₁'⟩, hsp⟩ hLA hLB hio
  subst hdd
  exact ⟨g * n⁻¹, hg₂, d'', hdd', hd''⟩
end GlobalTheory.LocOver.SameDC
