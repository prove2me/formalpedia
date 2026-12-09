-- Prove2me | solution 1 for Formalism.L2.Col.fv_tieL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T18:41:28.668136+00:00
-- url     : https://prove2.me/submissions/1bb3d43e-47f4-4e85-b2a9-03f5805608b9

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Theorems.hex_7c.hex_1e.Thm_Formalism_L2_Col_fv_psi_pull
import Theorems.hex_9a.hex_ca.Thm_Formalism_L2_Col_fv_f_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_9d.hex_b9.Thm_Formalism_L2_Col_Deco_Ok_Lsh_le_at
import Theorems.hex_61.hex_ca.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_N
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
variable (h : BasePi ST π)
variable (SG : Finset (Pl E)) (c₀ : DiaG E ST)
namespace Formalism.L2.Col
theorem _root_.solution (ha : SepElt ST (cO E π)) (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hyU : y ∈ UAd hc n)
    (d : DecoSet E n ST SG) (hd : decoOfD n ST SG c₀ y = d) (P : ST) (hov : IsOver v P.1) {t : 𝓞 E}
    (htt : cO E π * t - 1 ∈ P.1.asIdeal) (z : Sp E n) (hzL : z ∈ d.1.Lsh)
    (ht : (((bc (prV (E := E) v) y)⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)).1 *ᵥ
        fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈ baseDualV hc n ST v) :
    d.1.f P z = (c₀ P).1 * Ideal.Quotient.mk P.1.asIdeal t * rll_psi hc n v h P.1 ⟨_, ht⟩ := by
  obtain ⟨hN, hf⟩ := fv_f_eq hc n SG c₀ y hyU d hd P z (d.2.Lsh_le_at ha P hzL)
  have hzN : cO E π • z ∈ Formalism.UG.CS.globLat y (stdLat E n) := by
    rw [← hN]
    exact d.2.smul_Lsh_mem_N ha.conj hzL
  have h1 : Ideal.Quotient.mk P.1.asIdeal t * Ideal.Quotient.mk P.1.asIdeal (cO E π) = 1 := by
    rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk P.1.asIdeal), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 htt
  rw [hf, fv_psi_pull hc n v h P.2 hov y z hzN ht, mul_assoc, ← mul_assoc (Ideal.Quotient.mk P.1.asIdeal t), h1, one_mul]
end Formalism.L2.Col
