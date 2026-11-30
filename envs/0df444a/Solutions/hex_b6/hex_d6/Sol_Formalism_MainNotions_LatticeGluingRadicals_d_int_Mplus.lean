-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_int_Mplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:24:58.952635+00:00
-- url     : https://prove2.me/submissions/3960b335-e984-48b7-a438-a9d354de11ef

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_98.hex_94.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_nat_mem_bar
import Theorems.hex_d0.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_zero
import Theorems.hex_ba.hex_26.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_span
import Theorems.hex_fa.hex_da.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_frame_mem
import Theorems.hex_ae.hex_c2.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_frameAct_mem
import Theorems.hex_76.hex_87.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_d_frame__lp_5ec18a53267b
import Theorems.hex_bd.hex_cd.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_int_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hun : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (hz : F.zt = F.fl.z) {g : ℕ} (hg : g ≠ 0)
    (hFix : IsFixedConv Λ g F) (hzΛ : F.fl.z ∈ Λ) (P : HeightOneSpectrum (𝓞 E))
    (hgP : (g : 𝓞 E) ∈ P.asIdeal) {Y Y' : S.V} (hY : Y ∈ orth S (Xplus F))
    (hY' : Y' ∈ orth S (Xplus F')) (hu : Y - Y' ∈ d_lp P (Ideal.span {(g : 𝓞 E)} • Λ))
    (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (hξ : AdmWit Λ g F F' ξ) :
    ∀ m ∈ Mplus Λ g F F' ξ, d_PInt P (S.hT m Y) := by
  refine d_PInt_span P Y _ ?_
  rintro m ((hm | hm) | hm)
  · rw [(a_mem_orth _ _).1 hY m (Submodule.mem_sup_left hm.2)]
    exact d_PInt_zero P
  · rw [Set.mem_singleton_iff] at hm
    rw [hm, hz, (a_mem_orth _ _).1 hY _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
    exact d_PInt_zero P
  · obtain ⟨b, rfl⟩ := hm
    have e : S.hT (((g : E)⁻¹) • (frame F' b - frameAct (frame F) ξ b)) Y =
        S.hT (frame F' b) Y / g := by
      rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply,
        (a_mem_orth _ _).1 hY _ (d_frameAct_mem F ξ b), sub_zero, starRingEnd_apply, star_inv₀,
        star_natCast]
      ring
    rw [e]
    exact d_int_prime hun P hg hY' hu (d_frame_mem F' b)
      (d_frame'_lp hFix hzΛ hξ (d_bar P) ((d_nat_mem_bar P g).2 hgP) b)
end Formalism.MainNotions.LatticeGluingRadicals
