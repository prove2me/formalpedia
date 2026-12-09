-- Prove2me | solution 1 for Formalism.L2.Ker.levQ_lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:38:02.356308+00:00
-- url     : https://prove2.me/submissions/ee8de465-aadf-408b-8c2d-7149afbcd6a2

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {G : ChGlob X R.m} {m2 : ℕ} (hOk : L.Ok Ch sel mu cst G m2) (j : ℕ) (hj : cOf R j - 1 = 0) (bb : L.β j) (w : rowSG Pr sel mu) (hw : w.1 ∉ Pr.vGs)
    (c : ↥(L.levQ j bb ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩).H) (r : AutY X R j)
    (hr : r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j w.1) (L.h j bb w))
    (hx : ∀ x, r (Loc.inX X.E (R.N j) (cOf R j) x) = Loc.inX X.E (R.N j) (cOf R j) (c.1.1 x)) :
    (((L.levQ j bb ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩).lam c : X.Kˣ) : X.K) =
      LocE.lamQB (resChar (mu : Chr X.F X.E X.K) w.1) (R.k + j) (R.N j) (((L.h j bb w)⁻¹ * r * L.h j bb w : AutY X R j)).toLinearMap := by
  rw [hOk.chrQ j bb ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩ c r hr hx]
  unfold chiInv
  have hn1 : Loc.n1Arg r = 0 := by
    unfold Loc.n1Arg
    rw [hj, Finset.range_zero, Finset.sum_empty]
  rw [hn1, hOk.cst_ok.psi_int _ 0 ciIntAt_zero, inv_one, one_mul]
  unfold lamRow
  rw [if_neg hw]
end Formalism.L2.Ker
