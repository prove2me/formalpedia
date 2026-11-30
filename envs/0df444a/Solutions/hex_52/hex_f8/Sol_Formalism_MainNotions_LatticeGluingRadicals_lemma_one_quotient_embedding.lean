-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.lemma_one_quotient_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:59.647506+00:00
-- url     : https://prove2.me/submissions/47e243ba-a605-463e-a6f7-075956541dcc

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
import Theorems.hex_53.hex_7b.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_psi_apply
import Theorems.hex_54.hex_96.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_psi_mem_gB
import Theorems.hex_47.hex_ca.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_psi_noZ
import Theorems.hex_4a.hex_22.Thm_Formalism_MainNotions_LatticeGluingRadicals_m_psi_ker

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
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (g : ℕ)
variable {Λ F F' g}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hdisj : Xplus F ⊓ Xplus F' = ⊥)
    (hX : Xsp F ≤ UUE Λ F F') (hX' : Xsp F' ≤ UUE Λ F F') :
    ∃ φ : (La Λ g F F' ⧸ (Thp Λ F F').comap (La Λ g F F').subtype) →ₗ[𝓞 E] gB Λ g F F',
      Function.Injective φ ∧ (∀ c, ((φ c : BQ Λ F F') ∈ noZ Λ F F')) ∧
      ∀ (x : La Λ g F F'), ∀ l ∈ Lrep Λ F, ∀ l' ∈ Lrep Λ F',
        (x : S.V) - l ∈ Xsp F → (x : S.V) - l' ∈ Xsp F' →
          ∃ h : l - l' ∈ BLat Λ F F',
            (φ (Submodule.Quotient.mk x) : BQ Λ F F') = Submodule.Quotient.mk ⟨l - l', h⟩ := by
  let ψ : La Λ g F F' →ₗ[𝓞 E] gB Λ g F F' :=
    LinearMap.codRestrict _ (m_psi hX hX') (m_psi_mem_gB hg hX hX')
  have hker : ∀ x : La Λ g F F', ψ x = 0 ↔ x ∈ (Thp Λ F F').comap (La Λ g F F').subtype := by
    intro x
    have h1 : x ∈ (Thp Λ F F').comap (La Λ g F F').subtype ↔ m_psi hX hX' x = 0 :=
      (m_psi_ker hz hz' hdisj hX hX' x).symm
    rw [h1]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  refine ⟨Submodule.liftQ _ ψ (fun x hx => LinearMap.mem_ker.2 ((hker x).2 hx)), ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
    ext x
    rw [LinearMap.mem_ker, hker]
  · intro c
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ c
    exact m_psi_noZ hX hX' x
  · intro x l hl l' hl' h h'
    exact ⟨m_diff_mem hX hX' hl hl' h h', m_psi_apply hX hX' x hl hl' h h'⟩
end Formalism.MainNotions.LatticeGluingRadicals
