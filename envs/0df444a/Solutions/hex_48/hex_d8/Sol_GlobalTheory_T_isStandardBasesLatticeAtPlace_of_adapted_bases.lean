-- Prove2me | solution 1 for GlobalTheory.T.isStandardBasesLatticeAtPlace_of_adapted_bases
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:42.601482+00:00
-- url     : https://prove2.me/submissions/80873cef-f00e-4ad6-ae43-f86e916269e2

import Mathlib
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBasesStatement
import Theorems.hex_3d.hex_dd.Thm_Formalism_MainNotions_UnusedSlot33_HK_cc_mul_cc
import Theorems.hex_69.hex_ef.Thm_GlobalTheory_InducedType_sigmaOf_mul
import Theorems.hex_7f.hex_ee.Thm_GlobalTheory_InducedType_sigmaOf_one
import Theorems.hex_01.hex_55.Thm_GlobalTheory_JetTieCompare_exists_tauHom
import Theorems.hex_e6.hex_fa.Thm_GlobalTheory_KerStd_AdBas_locBasis_of
import Theorems.hex_0e.hex_8b.Thm_GlobalTheory_KerStd_norm_tauEmb_posPl_conj_eq
import Theorems.hex_8d.hex_14.Thm_GlobalTheory_T_partnerPlace_involutive_norm_conj_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
namespace GlobalTheory.KerStd.AdBas
variable {D : D7}
theorem conj_conj' (x : D.host.E) : D.host.conj (D.host.conj x) = x := by
  have h : D.host.conj * D.host.conj = 1 := by
    have := InducedType.sigmaOf_mul D.host (D.R.cc) (D.R.cc)
    rw [UnusedSlot33.HK.cc_mul_cc, InducedType.sigmaOf_one] at this
    exact this.symm
  exact congrArg (fun f : D.host.E ≃ₐ[ℚ] D.host.E => f x) h
end GlobalTheory.KerStd.AdBas
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
namespace GlobalTheory.KerStd.AdBas
variable {D : D7}
theorem dualM_left {N : ℕ} (M : Matrix (Fin N) (Fin N) D.host.E) (hM : M.det ≠ 0) :
    ((Formalism.L2.Ker.dualM M).map D.host.conj).transpose * M = 1 := by
  let c : D.host.E →+* D.host.E := (D.host.conj : D.host.E ≃ₐ[ℚ] D.host.E).toRingEquiv.toRingHom
  have hc : ∀ x, c (c x) = x := fun x => conj_conj' x
  have hdet : ((M.map c).transpose).det ≠ 0 := by
    rw [Matrix.det_transpose]
    have := c.map_det M
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero c).2 hM
  have h1 : (M.map c).transpose * Formalism.L2.Ker.dualM M = 1 :=
    Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)
  have h2 := congrArg (fun X => X.map c) h1
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero c) (map_one c)] at h2
  have h3 : ((M.map c).transpose).map c = M.transpose := by
    ext i j; simp [hc]
  rw [h3] at h2
  have h4 := congrArg Matrix.transpose h2
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h4
  exact h4
end GlobalTheory.KerStd.AdBas
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace GlobalTheory.KerStd
open GlobalTheory.KerStd.AdBas
theorem stdBases_of_basR : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N : ℕ)
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E), L.FG →
    (∀ τ, GL3Columns.BasR D lam τ L ((P τ).map (tauEmb D lam τ))) →
    (∀ τ τ', Formalism.L2.Ker.ConjPr lam τ τ' → P τ' = Formalism.L2.Ker.dualM (P τ)) → StdBases D lam L P := by
  intro D p _ lam N L P hfg hB hconj
  have hloc : ∀ τ, LocBasisW D (tauEmb D lam τ) L (P τ) := fun τ => by
    obtain ⟨ρ, hρ⟩ := GlobalTheory.JetTieCompare.exists_tauHom D lam τ
    obtain ⟨h1, h2, h3⟩ := hB τ
    rw [hρ] at h1 h2 h3 ⊢
    exact locBasis_of D ρ L hfg (P τ) h1 h2 h3
  have hdet : ∀ τ, (P τ).det ≠ 0 := fun τ => (hloc τ).1
  refine ⟨hloc, fun hcl z => ?_, fun hd τ => ?_⟩
  · have hc : Formalism.L2.Ker.ConjPr lam (tauPl D z) (tauPl D (posPl D p z 1)) := fun x => by
      rw [norm_tauEmb_posPl_conj_eq D p lam hcl z]
    rw [hconj _ _ hc]
    exact dualM_left _ (hdet _)
  · obtain ⟨-, -, hn⟩ := GlobalTheory.T.partnerPlace_involutive_norm_conj_eq D p lam hd τ
    have hc : Formalism.L2.Ker.ConjPr lam τ (tauSg D τ) := fun x => by rw [hn]
    rw [hconj _ _ hc]
    exact dualM_left _ (hdet _)
end GlobalTheory.KerStd
end
end
end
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E), L.FG → (∀ τ, GL3Columns.BasR D lam τ L ((P τ).map (tauEmb D lam τ))) → (∀ τ τ', Formalism.L2.Ker.ConjPr lam τ τ' → P τ' = Formalism.L2.Ker.dualM (P τ)) → StdBases D lam L P := by
  first | exact @GlobalTheory.KerStd.stdBases_of_basR | exact GlobalTheory.KerStd.stdBases_of_basR | (intros; apply GlobalTheory.KerStd.stdBases_of_basR <;> assumption)
