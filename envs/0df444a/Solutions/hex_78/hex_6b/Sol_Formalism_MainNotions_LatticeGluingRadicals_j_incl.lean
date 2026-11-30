-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:26.232204+00:00
-- url     : https://prove2.me/submissions/c9fa4cb7-1b4c-42c1-b2bf-c7b87bec7fb6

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
import Theorems.hex_19.hex_44.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_mem_dualIn
import Theorems.hex_15.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_range
import Theorems.hex_11.hex_07.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_matEquiv_apply
import Theorems.hex_fd.hex_54.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_hT_iota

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {u w : Fin e → S.V} (hou : ∀ i j, i ≠ j → S.hT (u i) (u j) = 0)
    (ha : ∀ i, S.hT (u i) (u i) ≠ 0) {L₁ L₂ : Submodule (𝓞 E) S.V}
    (hs₁ : spanE S L₁ = Submodule.span E (Set.range u)) (B : Matrix (Fin e) (Fin e) E) (g : ℕ) (hg : 0 < g)
    (hint : ∀ x y : Fin e → E, j_iota u x ∈ L₁ → j_iota w y ∈ L₂ →
      ∃ o : 𝓞 E, ∑ i, star (x i) * ∑ j, B i j * y j = (g : E) * (o : E))
    (hd : (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B).det ≠ 0) :
    ∀ y ∈ L₂.comap (j_iotaO w), ∃ d ∈ (dualIn S L₁).comap (j_iotaO u),
      j_matEquiv (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B) hd y = (g : E) • d := by
  intro y hy
  have hgE : (g : E) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨(g : E)⁻¹ • j_matEquiv _ hd y, ?_, by rw [smul_smul, mul_inv_cancel₀ hgE, one_smul]⟩
  show j_iota u _ ∈ dualIn S L₁
  refine g_mem_dualIn.2 ⟨?_, ?_⟩
  · intro v hv
    have hv' : v ∈ LinearMap.range (j_iota u) := by
      rw [j_iota_range, ← hs₁]; exact Submodule.subset_span hv
    obtain ⟨x, rfl⟩ := hv'
    obtain ⟨o, ho⟩ := hint x y hv hy
    refine ⟨o, ?_⟩
    rw [j_hT_iota hou]
    have : ∑ i, star (x i) * S.hT (u i) (u i) *
        ((g : E)⁻¹ • j_matEquiv (Matrix.diagonal (fun i => (S.hT (u i) (u i))⁻¹) * B) hd y) i =
        (g : E)⁻¹ * ∑ i, star (x i) * ∑ j, B i j * y j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply, j_matEquiv_apply, smul_eq_mul]
      have := ha i
      field_simp
    rw [this, ho]
    field_simp
  · rw [hs₁, ← j_iota_range]
    exact ⟨_, rfl⟩
end Formalism.MainNotions.LatticeGluingRadicals
