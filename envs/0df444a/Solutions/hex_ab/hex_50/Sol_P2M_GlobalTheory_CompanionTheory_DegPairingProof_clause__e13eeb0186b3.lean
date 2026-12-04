-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_DegPairingProof_clause__e13eeb0186b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:26.64553+00:00
-- url     : https://prove2.me/submissions/55a5a9d2-1e6d-4b74-b082-3cd0d780557b

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_2a.hex_7b.Thm_GlobalTheory_CompanionTheory_DegPairingProof_logSizeM_nonneg
import Theorems.hex_97.hex_15.Thm_GlobalTheory_CompanionTheory_DegPairingProof_det_bound
import Theorems.hex_23.hex_24.Thm_GlobalTheory_CompanionTheory_DegPairingProof_logAbs_twConj
import Theorems.hex_e1.hex_ac.Thm_GlobalTheory_CompanionTheory_DegPairingProof_deg_top
import Theorems.hex_3e.hex_d0.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__a18bff539abe
import Theorems.hex_4f.hex_c1.Thm_GlobalTheory_CompanionTheory_DegPairingProof_cK_nonneg
import Theorems.hex_8a.hex_a4.Thm_GlobalTheory_CompanionTheory_DegPairingProof_logSize_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (hMF : MulF) (hMI : MulI) (hSz : SzFin) (hL : LogAbsBasic) (hC : ConjPlaces) (hB : DegBasisG)
    (x : GA E n) (d : GL (Fin n) E) :
    |deg x (⊤ : Submodule E (Fin n → E))| ≤
      n * (cK E n + 1) * (1 + logSize (twConj (thetaA E n) x (ratGL E n d))) := by
  rw [deg_top hMF hMI hB x, logSize_eq]
  have e := logAbs_twConj hL hC x d
  generalize twConj (thetaA E n) x (ratGL E n d) = δ at e ⊢
  have u1 := det_bound hMF hMI hSz hL hC δ
  have u2 := det_bound hMF hMI hSz hL hC (δ⁻¹ : GA E n)
  have hinv : logAbs (δ⁻¹ : GA E n).val.det = -logAbs δ.val.det := by
    have hu : IsUnit δ.val.det := Matrix.isUnits_det_units _
    have hu' : IsUnit (δ⁻¹ : GA E n).val.det := Matrix.isUnits_det_units _
    have hmul : (δ⁻¹ : GA E n).val.det * δ.val.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    have h1 := (hL E).2.1 _ _ hu' hu
    have h2 := (hL E).2.2 1 one_ne_zero
    rw [map_one] at h2
    rw [hmul, h2] at h1
    linarith
  rw [hinv] at u2
  exact arith₂ n (cK E n) _ _ _ _ (Nat.cast_nonneg _) cK_nonneg (logSizeM_nonneg _) (logSizeM_nonneg _) e u1 u2
end GlobalTheory.CompanionTheory.DegPairingProof
