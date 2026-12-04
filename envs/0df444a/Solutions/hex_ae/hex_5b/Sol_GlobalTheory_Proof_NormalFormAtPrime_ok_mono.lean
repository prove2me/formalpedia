-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.ok_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:04:29.831623+00:00
-- url     : https://prove2.me/submissions/35030208-c3a4-484d-974a-bb8211dfdc9d

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_22.hex_62.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_pow_mono
import Theorems.hex_f0.hex_4f.Thm_GlobalTheory_Proof_NormalFormAtPrime_intAt_inv_pow_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
variable {Ch sel mu}
namespace GlobalTheory.Proof.NormalFormAtPrime
theorem _root_.solution {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
    (H : L.Ok Ch sel mu cst G m2) {A' B' : ℕ} (hA : cst.A ≤ A') (hB : cst.B ≤ B') :
    L.Ok Ch sel mu { cst with A := A', B := B' } G m2 := by
  have hX : ∀ i, i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu) (x : HomE X.E (R.N i) (R.N (i + 1))),
      XiAt Ch sel mu { cst with A := A', B := B' } i P (L.h i al P) (L.h (i + 1) be P) x =
        XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
    intro i hi al be P x
    unfold XiAt
    rw [H.deep A' B' hA hB i hi al be P]
  exact { H with
    cst_ok := ⟨H.cst_ok.psi_add, H.cst_ok.psi_int, H.cst_ok.psi_ne, H.cst_ok.D_pos, H.cst_ok.sq_sq, H.cst_ok.M_pos,
      H.cst_ok.M_le_A.trans hA, H.cst_ok.M_le_B.trans hB, H.cst_ok.B_pos.trans hB⟩
    deep := fun A'' B'' h1 h2 i hi al be P =>
      (H.deep A'' B'' (hA.trans h1) (hB.trans h2) i hi al be P).trans (H.deep A' B' hA hB i hi al be P).symm
    xiSupp := fun i hi al be P x hx s l => intAt_pow_mono hA (H.xiSupp i hi al be P x (by rwa [hX i hi] at hx) s l)
    xiInv := fun i hi al be P x z hz => by
      rw [hX i hi, hX i hi]
      exact H.xiInv i hi al be P x z fun s l => intAt_inv_pow_anti hB (hz s l)
    psiSuppX := fun al P x y hx s l => intAt_pow_mono hA (H.psiSuppX al P x y hx s l)
    psiInvX := fun al P x z y hz => H.psiInvX al P x z y fun s l => intAt_inv_pow_anti hB (hz s l) }
end GlobalTheory.Proof.NormalFormAtPrime
