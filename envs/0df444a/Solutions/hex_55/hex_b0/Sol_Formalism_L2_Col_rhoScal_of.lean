-- Prove2me | solution 1 for Formalism.L2.Col.rhoScal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:40:48.647171+00:00
-- url     : https://prove2.me/submissions/cda88f31-1bbf-4077-8be8-162fe11c826c

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
variable {W Λ Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (Am : Amb X) (u : Pr.Word) (hc : Formalism.BasicNotions.CMData X.F X.E)
    (h1 : MuDetTie W Λ Ch sel mu cst G.chr hc u) (h2 : ChiDetTie W Λ σ₀ G.chr hc Am u) : RhoScal W Λ Ch sel mu cst G Am u := by
  intro i hi c c'
  have a := h1 i hi i (Or.inl rfl) c
  have b := h1 i hi (i + 1) (Or.inr rfl) c'
  have e := h2 i hi c c'
  unfold scalK
  rw [← a, ← b]
  unfold rhoK rhoK'
  rw [dif_pos hc, dif_pos hc]
  set A := Formalism.L2.DIV.detTw hc.sig (G.chr.muAt i) (repPt W Λ hc u i c)
  set B := Formalism.L2.DIV.detTw hc.sig (G.chr.muAt i) (repPt W Λ hc u (i + 1) c')
  set C := (Formalism.L2.DIV.detTw hc.sig G.chr.chi (repPt W Λ hc u i c)) ^ (-((R.N (i + 1) / 2 : ℕ) : ℤ))
  set D := (Formalism.L2.DIV.detTw hc.sig G.chr.chi (repPt W Λ hc u (i + 1) c')) ^ (((R.N i / 2 : ℕ) : ℤ))
  have e' : σ₀ (C : X.K) * σ₀ (D : X.K) * Am.chiF (R.N i) (R.N (i + 1)) (repN W Λ u i c) (repN W Λ u (i + 1) c') = 1 := by
    rw [← map_mul, ← Units.val_mul]
    exact e
  have hB : (((B⁻¹ : X.Kˣ) : X.K))⁻¹ = (B : X.K) := by
    rw [Units.val_inv_eq_inv_val, inv_inv]
  rw [hB, Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul]
  calc σ₀ ((A⁻¹ : X.Kˣ) : X.K) * σ₀ (C : X.K) * (σ₀ (B : X.K) * σ₀ (D : X.K)) *
        Am.chiF (R.N i) (R.N (i + 1)) (repN W Λ u i c) (repN W Λ u (i + 1) c')
      = σ₀ ((A⁻¹ : X.Kˣ) : X.K) * σ₀ (B : X.K) *
          (σ₀ (C : X.K) * σ₀ (D : X.K) * Am.chiF (R.N i) (R.N (i + 1)) (repN W Λ u i c) (repN W Λ u (i + 1) c')) := by ring
    _ = σ₀ ((A⁻¹ : X.Kˣ) : X.K) * σ₀ (B : X.K) := by rw [e', mul_one]
end Formalism.L2.Col
