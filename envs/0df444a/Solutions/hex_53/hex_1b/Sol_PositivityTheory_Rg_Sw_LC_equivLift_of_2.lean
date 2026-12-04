-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.LC.equivLift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:22:14.289603+00:00
-- url     : https://prove2.me/submissions/9c7f7c35-feab-4f4e-83cc-7d591d1d587b

import Definitions.hex_61.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SymKEqZeroOfOm
import Definitions.hex_95.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_BoxLeFirstFamily
import Theorems.hex_7b.hex_ca.Thm_PositivityTheory_Rg_Sw_LC_CoreD_box_le_first_family
import Theorems.hex_5b.hex_65.Thm_PositivityTheory_Rg_Sw_LC_CoreD_rr_aeval
import Theorems.hex_27.hex_bb.Thm_PositivityTheory_Rg_Sw_LC_CoreD_aeval_ker
import Theorems.hex_d7.hex_4c.Thm_PositivityTheory_Rg_Sw_LC_CoreD_exists_q
import Theorems.hex_cf.hex_e0.Thm_PositivityTheory_Rg_Sw_LC_CoreD_mem_S_of
import Theorems.hex_88.hex_88.Thm_PositivityTheory_Rg_Sw_LC_CoreD_symK_eq_zero_of_Om
import Theorems.hex_37.hex_fd.Thm_PositivityTheory_Rg_Sw_LC_CoreD_symbol_first_family_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open CoreD
namespace PositivityTheory.Rg.Sw.LC
theorem _root_.solution (hFFT : PositivityTheory.Rg.Sw.FFT) (_hSF : SemiFam) (hD : Dens) (hS : SymKComm) (hI : InvOp)
    (hF : FormFacts) : EquivLift := by
  intro m n ε c hc R t ht htk
  obtain ⟨-, -, -, hF4, hF5⟩ := hF m n ε c hc
  have hadj : ∀ (i j : Fin n) (s u : Sym m n), psi (symK ε i j s) u = psi s (symK ε j i u) := fun i j s u => by
    have := (hF5 i j s u).2
    simpa [psi] using this
  have hV : ∀ (i j : Fin n), ∀ f ∈ box ε (R : Set (Fin m → ℕ)), KopL ε i j f ∈ box ε (R : Set (Fin m → ℕ)) :=
    fun i j f hf => hF4 i j _ f hf
  obtain ⟨s, hs1, hs2⟩ := hD m n ε R t (fun f hf => box_le_first_family _ (ht f hf))
  set N := s.totalDegree
  let x : S (n := n) ε N := ⟨s, mem_S_of hs1⟩
  obtain ⟨q, hq0, hq⟩ := exists_q hadj N
  set y := Polynomial.aeval (OmS ε N) q x with hy
  have ht' : OmH (R : Set (Fin m → ℕ)) hV (t ∘ₗ (box ε (R : Set (Fin m → ℕ))).subtype) = 0 := by
    rw [OmH, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun ij _ => ?_
    have h0 : Ad (KopL ε ij.2 ij.1) (KV (R : Set (Fin m → ℕ)) hV ij.2 ij.1) (t ∘ₗ (box ε (R : Set (Fin m → ℕ))).subtype) = 0 := by
      refine LinearMap.ext fun f => ?_
      simp [Ad, KV, LinearMap.restrict_apply, htk ij.2 ij.1 f.1 f.2]
    rw [Module.End.mul_apply, h0, map_zero]
  have hrx : rr (R : Set (Fin m → ℕ)) N x = t ∘ₗ (box ε (R : Set (Fin m → ℕ))).subtype := by
    refine LinearMap.ext fun f => ?_
    exact hs2 f.1 f.2
  have hry : rr (R : Set (Fin m → ℕ)) N y = t ∘ₗ (box ε (R : Set (Fin m → ℕ))).subtype := by
    rw [hy, rr_aeval _ hV hS, hrx, aeval_ker _ _ ht', hq0, one_smul]
  have hy0 : Om ε y.1 = 0 := congrArg Subtype.val (hq x)
  have hsym : ∀ i j, symK ε i j y.1 = 0 := symK_eq_zero_of_Om hadj _ hy0
  obtain ⟨w, hw, hwf⟩ := hI hFFT m n ε c hc y.1 (symbol_first_family_of_mem y.2) hsym
  refine ⟨w, hw, fun f hf => ?_⟩
  have h1 : op y.1 f = t f := LinearMap.congr_fun hry ⟨f, hf⟩
  rw [← h1, hwf f (box_le_first_family _ hf)]
end PositivityTheory.Rg.Sw.LC
