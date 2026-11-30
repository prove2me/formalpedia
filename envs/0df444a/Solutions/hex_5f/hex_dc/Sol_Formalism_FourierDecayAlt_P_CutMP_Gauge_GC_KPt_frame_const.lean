-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt.frame_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:07.775932+00:00
-- url     : https://prove2.me/submissions/3ea7c0a6-f4c8-41a5-8351-0c0c8a4f183a

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Theorems.hex_11.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_mulVec
import Theorems.hex_d3.hex_59.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_herm_conj
import Theorems.hex_a4.hex_fd.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_herm_proj
import Theorems.hex_f5.hex_f8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_fix
import Theorems.hex_02.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_sq
import Theorems.hex_53.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_reflB_mem_UWset
import Theorems.hex_89.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_muZ_uwb
import Theorems.hex_c7.hex_73.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_uwb_glev
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_bf.hex_70.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_glev_unit
import Theorems.hex_e2.hex_d5.Thm_Formalism_FourierDecayAlt_Q_TInvW_glev_unit
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {m : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hsec : CSec k r z z' μsec) {ζ₀ : ℂ} (hζ₀ : Tz k r z * Tz k r z' < Complex.normSq ζ₀)
    {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hB : IsFrameOf k r [(NF.muZ k r μsec ζ₀)⁻¹ *ᵥ z, z'] Bs) {ζ : ℂ} (hζ : Tz k r z * Tz k r z' < Complex.normSq ζ) :
    IsFrameOf k r [(NF.muZ k r μsec ζ)⁻¹ *ᵥ z, z'] Bs := by
  obtain ⟨hBw, hon, horth⟩ := hB
  set g₀ := NF.muZ k r μsec ζ₀ with hg₀def
  set g := NF.muZ k r μsec ζ with hgdef
  have hg₀ : g₀ ∈ Glev k r (Fin.last r) :=
    Formalism.FourierDecayAlt.P.NFRadRedA.uwb_glev (Formalism.FourierDecayAlt.P.NFRadRedA.muZ_uwb hsec.1 hζ₀)
  have hg : g ∈ Glev k r (Fin.last r) :=
    Formalism.FourierDecayAlt.P.NFRadRedA.uwb_glev (Formalism.FourierDecayAlt.P.NFRadRedA.muZ_uwb hsec.1 hζ)
  have hy₀ : ∀ a, herm (Hpk k r) (Bs a) (g₀⁻¹ *ᵥ z) = 0 := fun a => horth a _ (by simp)
  have hz'0 : ∀ a, herm (Hpk k r) (Bs a) z' = 0 := fun a => horth a _ (by simp)
  set R := reflB (k := k) (r := r) Bs with hRdef
  have hR : R ∈ UWset k r z' := reflB_mem_UWset hBw hon hz'0
  have hRR : R * R = 1 := reflB_sq hon
  have hRx₀ : R *ᵥ (g₀⁻¹ *ᵥ z) = g₀⁻¹ *ᵥ z :=
    reflB_fix fun a => by rw [herm_conj (Bs a) (g₀⁻¹ *ᵥ z), hy₀ a, star_zero]
  obtain ⟨hu₀1, hu₀2⟩ := Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.glev_unit hg₀
  obtain ⟨hu1, hu2⟩ := Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.glev_unit hg
  have hdetH : IsUnit (Hpk k r).det := by
    have := congrArg Matrix.det (Formalism.QuantumDeterminants.hpkFacts k r).2.1
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.2 ⟨_, this⟩
  have hG := Formalism.QuantumDeterminants.uHGroup _ (Hpk k r) hdetH
  set h₀ := g₀ * R * g₀⁻¹ with hh₀def
  have hg₀inv : g₀⁻¹ ∈ UH (Hpk k r) := (hG.2.2 g₀ hg₀.1).2
  have hfix₀ : ∀ a : Fin r, g₀ *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g₀ *ᵥ bvec (esI k r a) = bvec (esI k r a) :=
    fun a => hg₀.2 a (by rw [Fin.val_last]; exact a.isLt)
  have hinvfix : ∀ v : Fin (2 * r + k + 1) → ℂ, g₀ *ᵥ v = v → g₀⁻¹ *ᵥ v = v := by
    intro v hv
    calc g₀⁻¹ *ᵥ v = g₀⁻¹ *ᵥ (g₀ *ᵥ v) := by rw [hv]
      _ = v := by rw [Matrix.mulVec_mulVec, hu₀1, Matrix.one_mulVec]
  have hh₀ : h₀ ∈ UWset k r z := by
    refine ⟨hG.2.1 _ (hG.2.1 _ hg₀.1 _ hR.1) _ hg₀inv, fun a => ⟨?_, ?_⟩, ?_⟩
    · rw [hh₀def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinvfix _ (hfix₀ a).1, (hR.2.1 a).1, (hfix₀ a).1]
    · rw [hh₀def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinvfix _ (hfix₀ a).2, (hR.2.1 a).2, (hfix₀ a).2]
    · rw [hh₀def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRx₀, Matrix.mulVec_mulVec, hu₀2,
        Matrix.one_mulVec]
  have hst₀ : (h₀, R) ∈ NF.Stab k r z z' μsec ζ₀ := by
    refine ⟨hh₀, hR, ?_⟩
    show g₀ * R * g₀⁻¹ * g₀ * R = g₀
    rw [Matrix.mul_assoc (g₀ * R), hu₀1, Matrix.mul_one, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hst : (h₀, R) ∈ NF.Stab k r z z' μsec ζ := by
    rw [← hsec.2 ζ₀ ζ hζ₀ hζ]; exact hst₀
  have hrel : h₀ * g * R = g := hst.2.2
  have hh₀sq : h₀ * h₀ = 1 := by
    rw [hh₀def]
    calc g₀ * R * g₀⁻¹ * (g₀ * R * g₀⁻¹) = g₀ * (R * (g₀⁻¹ * g₀) * R) * g₀⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu₀1, Matrix.mul_one, hRR, Matrix.mul_one, hu₀2]
  set x := g⁻¹ *ᵥ z with hxdef
  have hgx : g *ᵥ x = z := by rw [hxdef, Matrix.mulVec_mulVec, hu2, Matrix.one_mulVec]
  have hRx : R *ᵥ x = x := by
    have e1 : h₀ *ᵥ (g *ᵥ (R *ᵥ x)) = z := by
      rw [Matrix.mulVec_mulVec (R *ᵥ x) h₀ g, Matrix.mulVec_mulVec x (h₀ * g) R, hrel, hgx]
    have e2 : g *ᵥ (R *ᵥ x) = z := by
      calc g *ᵥ (R *ᵥ x) = h₀ *ᵥ (h₀ *ᵥ (g *ᵥ (R *ᵥ x))) := by
            rw [Matrix.mulVec_mulVec (g *ᵥ (R *ᵥ x)) h₀ h₀, hh₀sq, Matrix.one_mulVec]
        _ = h₀ *ᵥ z := by rw [e1]
        _ = z := hh₀.2.2
    calc R *ᵥ x = g⁻¹ *ᵥ (g *ᵥ (R *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec (R *ᵥ x) g⁻¹ g, hu1, Matrix.one_mulVec]
      _ = x := by rw [e2]
  have hPx : ∑ a, herm (Hpk k r) x (Bs a) • Bs a = 0 := by
    have := hRx
    rw [reflB_mulVec, sub_eq_self, smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have hxB : ∀ a, herm (Hpk k r) (Bs a) x = 0 := by
    intro a
    have h1 := herm_proj hon x a
    rw [hPx] at h1
    have h0 : herm (Hpk k r) (0 : Fin (2 * r + k + 1) → ℂ) (Bs a) = 0 := by simp [herm]
    rw [h0] at h1
    rw [herm_conj x (Bs a), ← h1, star_zero]
  refine ⟨hBw, hon, fun a v hv => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact hxB a
  · exact hz'0 a
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
