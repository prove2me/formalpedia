-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PerConj.cev_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:14.476619+00:00
-- url     : https://prove2.me/submissions/6da0d2ea-80bc-4ae8-aa3f-c903d59edf54

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_a6.hex_5f.Thm_Formalism_L2_Col_evFr_actP
import Theorems.hex_c8.hex_53.Thm_Formalism_L2_Col_fnOf_tr
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ed.hex_de.Thm_GlobalTheory_Mem_Col2_trFr_apply
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerConj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ) {n : ℕ} (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.PerConj
theorem _root_.solution [StarRing E] (hE : ∀ τ x, embAt σ emb τ (star x) = starRingEnd ℂ (embAt σ emb τ x)) (γ : GL (Fin n) E)
    (hγ : (γ : Matrix (Fin n) (Fin n) E)ᴴ * (γ : Matrix (Fin n) (Fin n) E) = 1) (c : Kˣ) (hc : ∃ m : ℕ, 0 < m ∧ c ^ m = 1)
    (P : Pol ℂ ι n) :
    cev emb σ lam ((σ (c : K))⁻¹ • rhoP lam (embGL (embAt σ emb) γ) P) = trFr emb σ γ c (cev emb σ lam P) := by
  have h1 : starRingEnd ℂ (σ (c : K))⁻¹ = σ c := by
    obtain ⟨m, hm, hc⟩ := hc
    have h2 : σ (c : K) ^ m = 1 := by rw [← map_pow, ← Units.val_pow_eq_pow_val, hc, Units.val_one, map_one]
    have h3 : ‖σ (c : K)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h2 hm.ne'
    rw [Complex.inv_eq_conj h3, Complex.conj_conj]
  have h4 : ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = (γ : Matrix (Fin n) (Fin n) E)ᴴ := by
    rw [Matrix.coe_units_inv]
    exact Matrix.inv_eq_left_inv hγ
  funext y
  rw [map_smulₛₗ, h1, trFr_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine (congrFun (evFr_actP (Gr emb σ n) (starRingEnd ℂ) lam (embGL (embAt σ emb) γ) P) y).trans ?_
  refine Eq.trans ?_ (fnOf_tr (G := Gr emb σ n) (G' := Gr emb σ n) (shiftOf lam) 1
    (fun τ => ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (embAt σ emb τ))
    (MvPolynomial.map (starRingEnd ℂ) P) (frMul emb σ γ⁻¹ y) y fun _ => rfl).symm
  refine congrArg (fun M => fnOf (Gr emb σ n) (shiftOf lam) M (MvPolynomial.map (starRingEnd ℂ) P) y) ?_
  funext τ
  rw [h4, Pi.one_apply, Matrix.one_mul]
  ext a b
  exact (hE τ _).symm
end GlobalTheory.Mem.Col2.PerConj
