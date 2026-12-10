-- Prove2me | solution 1 for Formalism.L2.Ker.phiQ_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:32.75967+00:00
-- url     : https://prove2.me/submissions/88856fc4-3bfc-436e-942c-9ec77d6d0731

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_16.hex_34.Thm_Formalism_L2_Ker_phiZ_law
import Theorems.hex_39.hex_56.Thm_Formalism_L2_Ker_redMQ_sandwich
import Theorems.hex_94.hex_a3.Thm_Formalism_L2_Ker_intM_sandwich
import Theorems.hex_52.hex_a6.Thm_Formalism_L2_Ker_phiQ_eq
import Theorems.hex_5e.hex_0f.Thm_Formalism_L2_Ker_funLeft_zero
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
variable {P} {K : Type} [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    (k₀ r c' n' n : ℕ) (hc' : c' = 0) (hn' : r ≤ n') (hn : r ≤ n)
    {f : Sp E n' ≃ₗ[E] Sp E n'} (hf : f ∈ GLint E n' P) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ GLint E n P)
    (A Ai : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)) (Bi : Matrix (Fin n') (Fin n') (𝓞 E ⧸ P.asIdeal))
    (hA : ∀ v ∈ stdAt E n P, redV P (g v) = A.mulVec (redV P v))
    (lA : LLz r A) (lAi : LLz r Ai) (lB : LLz r (redMQ P f.toLinearMap)) (lBi : LLz r Bi) (h1 : Ai * A = 1) (h2 : redMQ P f.toLinearMap * Bi = 1)
    (y : HomE E n' n) :
    LocE.PhiQ q ξ k₀ r c' n' 0 n (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) =
      xiZ ξ (A.submatrix (Fin.castLE hn) (Fin.castLE hn)).det *
        xiZ ξ ((redMQ P f.toLinearMap).submatrix (Fin.castLE hn') (Fin.castLE hn')).det *
        LocE.PhiQ q ξ k₀ r c' n' 0 n (y ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) := by
  classical
  subst hc'
  rw [funLeft_zero]
  have e1 : (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap ∘ₗ (LinearMap.id : Sp E (n' + 0) →ₗ[E] Sp E (n' + 0)) : HomE E (n' + 0) (n + 0)) =
      g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap := rfl
  have e2 : (y ∘ₗ (LinearMap.id : Sp E (n' + 0) →ₗ[E] Sp E (n' + 0)) : HomE E (n' + 0) (n + 0)) = y := rfl
  rw [e1, e2, phiQ_eq hq hu ξ k₀ r n' n hn' hn, phiQ_eq hq hu ξ k₀ r n' n hn' hn]
  split_ifs with k1 k2 k2
  · exact (congrArg (phiZ ξ hn hn') (redMQ_sandwich P hf g A hA y k2)).trans (phiZ_law ξ hn hn' A Ai _ Bi lA lAi lB lBi h1 h2 _)
  · exact absurd ((intM_sandwich P hf hg y).1 k1) k2
  · exact absurd ((intM_sandwich P hf hg y).2 k2) k1
  · rw [mul_zero]
end Formalism.L2.Ker
