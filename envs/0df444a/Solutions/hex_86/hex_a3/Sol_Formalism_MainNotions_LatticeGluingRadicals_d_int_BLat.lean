-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_int_BLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:52.202737+00:00
-- url     : https://prove2.me/submissions/cb2f1d35-3b4f-422b-a898-c109965c1233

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
import Theorems.hex_98.hex_94.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_nat_mem_bar
import Theorems.hex_ec.hex_d7.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_le_lp
import Theorems.hex_a0.hex_05.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_PInt_cancel
import Theorems.hex_e1.hex_c0.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_hT_osmul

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
theorem _root_.solution {g : ℕ} (hgen : IsGeneric Λ g F F') (P : HeightOneSpectrum (𝓞 E)) {Y : S.V}
    (hM : (g : 𝓞 E) ∈ P.asIdeal → ∀ ξ, AdmWit Λ g F F' ξ →
      ∀ m ∈ Mplus Λ g F F' ξ, d_PInt P (S.hT m Y))
    (hUU : (g : 𝓞 E) ∉ P.asIdeal → ∀ m ∈ UU Λ F F', d_PInt P (S.hT m Y)) :
    ∀ m ∈ BLat Λ F F', d_PInt P (S.hT m Y) := by
  intro m hm
  obtain ⟨ξ, hξ, hloc⟩ := hgen
  have hmB : m ∈ d_lp (d_bar P) (BLat Λ F F') := d_le_lp _ _ hm
  by_cases hgP : (g : 𝓞 E) ∈ P.asIdeal
  · have e := (hloc (d_bar P)).1 ((d_nat_mem_bar P g).2 hgP)
    change m ∈ Formalism.HermitianLatticesTheory.localization₂ (d_bar P).asIdeal _ at hmB
    rw [e] at hmB
    obtain ⟨s, hs, hsm⟩ := hmB
    have := hM hgP ξ hξ _ hsm
    rw [d_hT_osmul] at this
    exact d_PInt_cancel hs this
  · have e := (hloc (d_bar P)).2 (fun h => hgP ((d_nat_mem_bar P g).1 h))
    change m ∈ Formalism.HermitianLatticesTheory.localization₂ (d_bar P).asIdeal _ at hmB
    rw [e] at hmB
    obtain ⟨s, hs, hsm⟩ := hmB
    have := hUU hgP _ hsm
    rw [d_hT_osmul] at this
    exact d_PInt_cancel hs this
end Formalism.MainNotions.LatticeGluingRadicals
