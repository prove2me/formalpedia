-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:42.384805+00:00
-- url     : https://prove2.me/submissions/427845e3-327e-4177-84c2-0cc49dbf12da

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
import Theorems.hex_c2.hex_1c.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HInd
import Theorems.hex_3e.hex_f9.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_disj
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_a3.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_BQ_finite
import Theorems.hex_52.hex_f8.Thm_Formalism_MainNotions_LatticeGluingRadicals_lemma_one_quotient_embedding
import Theorems.hex_1a.hex_65.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_card_quot_le
import Theorems.hex_b4.hex_be.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_card_ker_range
import Theorems.hex_0b.hex_4b.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_fbar_noZ
import Theorems.hex_cd.hex_6e.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_class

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hg : 0 < g) (hP : IsPair Λ F F' F'' β g)
    (hz : IsLift Λ F) (hz'' : IsLift Λ F'') (hG'' : Gval F F'' ≠ 0)
    {f : S.V →ₗ[E] E} (hf : k_IsZc F F'' f) (L : Submodule (𝓞 E) S.V)
    (hL : ∀ s ∈ L, ∃ x ∈ La Λ g F F', x ∈ radL Λ F F' F'' β ∧ k_al f β s = k_al f β x) :
    iIdx Λ g F F'' * g_idx L (integralPartOfModule f β L) ≤ Nat.card (gB Λ g F F'') := by
  have hU'' := a_HU Λ hΛ F F'' hz.2 hz''.2
  have hfin : Finite (BQ Λ F F'') := m_BQ_finite Λ F F'' hΛ
  obtain ⟨φ, h1, h2, -⟩ := lemma_one_quotient_embedding hg hz hz'' (a_disj (a_HInd F F'' hG''))
    (a_X_le hU'').1 (a_X_le hU'').2
  let π : gB Λ g F F'' →ₗ[𝓞 E] (E ⧸ k_O E) :=
    (k_fbar (Λ := Λ) hf hz.2 hz''.2) ∘ₗ (gB Λ g F F'').subtype
  rw [k_card_ker_range π]
  apply Nat.mul_le_mul
  ·
    have : iIdx Λ g F F'' ≤ Nat.card (LinearMap.ker π) :=
      Nat.card_le_card_of_injective
        (fun c => (⟨φ c, LinearMap.mem_ker.2 (k_fbar_noZ hf hz.2 hz''.2 (h2 c))⟩ : LinearMap.ker π))
        (fun a b hab => h1 (congrArg Subtype.val hab))
    exact this
  ·
    have hfr : Finite (LinearMap.range π) :=
      Finite.of_surjective π.rangeRestrict π.surjective_rangeRestrict
    unfold g_idx
    apply g_card_quot_le _ (fun s : L => (⟨Submodule.Quotient.mk (k_al f β (s : S.V)), by
      obtain ⟨x, hx, hr, e⟩ := hL s s.2
      obtain ⟨c, hc, hc'⟩ := k_class hg hP hU'' hG'' hf hz.2 hz''.2 hx hr
      exact ⟨⟨c, hc⟩, by rw [e]; exact hc'⟩⟩ : LinearMap.range π))
    intro s s' hss
    have h3 : (Submodule.Quotient.mk (k_al f β (s : S.V)) : E ⧸ k_O E) =
        Submodule.Quotient.mk (k_al f β (s' : S.V)) := congrArg Subtype.val hss
    rw [Submodule.Quotient.eq] at h3
    refine ⟨(s - s').2, ?_⟩
    show k_al f β ((s : S.V) - (s' : S.V)) ∈ k_O E
    rw [map_sub]
    exact h3
end Formalism.MainNotions.LatticeGluingRadicals
