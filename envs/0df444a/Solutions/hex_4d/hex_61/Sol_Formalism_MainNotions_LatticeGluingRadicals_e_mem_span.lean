-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.e_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:02:19.209344+00:00
-- url     : https://prove2.me/submissions/3961b322-a3f6-49bc-8731-283a7abb6713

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
import Theorems.hex_cd.hex_97.Thm_Formalism_MainNotions_LatticeGluingRadicals_e_den
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS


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
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (g : ℕ) (hg : 0 < g) (d : 𝓞 E)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), ((g : 𝓞 E) ∈ P.asIdeal) →
      ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ t * d ∈ Ideal.span {(g : 𝓞 E)}) :
    d ∈ Ideal.span {(g : 𝓞 E)} := by
  obtain ⟨s, hs1, hs2⟩ := e_den (W := 𝓞 E) g hg (Ideal.span {(g : 𝓞 E)}) d (fun P hP => by
    obtain ⟨t, ht, htd⟩ := h P hP
    exact Formalism.HermitianLatticesTheory.locBasic_mem_locS.2 ⟨t, ht, htd⟩)
  have : d = s • d - (s - 1) * d := by rw [smul_eq_mul]; ring
  rw [this]
  exact sub_mem hs2 (Ideal.mul_mem_right _ _ hs1)
end Formalism.MainNotions.LatticeGluingRadicals
