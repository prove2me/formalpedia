-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_NN_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:11.102447+00:00
-- url     : https://prove2.me/submissions/866edd37-e0e5-4371-b99d-b735c33054e0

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
import Theorems.hex_c6.hex_c8.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_lp_mono
import Theorems.hex_8b.hex_1a.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_glue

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
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hGl : d_Glue Λ)
    (hNd : UUE Λ F F' ⊓ orth S (UUE Λ F F') = ⊥) (P : HeightOneSpectrum (𝓞 E)) {g : ℕ}
    {ta ta' : E} {y y' Y Y' : S.V}
    (hY : Y ∈ UUE Λ F F') (hint : ∀ m ∈ BLat Λ F F', d_PInt P (S.hT m Y))
    (hu : Y - Y' ∈ d_lp P (Ideal.span {(g : 𝓞 E)} • Λ))
    (h1 : y + ta • F.fl.z - Y ∈ Xsp F) (h2 : y' + ta' • F'.fl.z - Y' ∈ Xsp F') :
    d_NN Λ g F F' P ta ta' y y' := by
  obtain ⟨θ, hθ, hl⟩ := d_glue hΛ hGl hNd P hY hint
  refine ⟨θ, hθ, θ + Y, hl, θ + Y', ?_, ?_, ?_, ?_⟩
  · have e : θ + Y' = (θ + Y) - (Y - Y') := by abel
    rw [e]
    exact sub_mem hl (d_lp_mono P Submodule.smul_le_right hu)
  · have e : θ + y + ta • F.fl.z - (θ + Y) = y + ta • F.fl.z - Y := by abel
    rw [e]; exact h1
  · have e : θ + y' + ta' • F'.fl.z - (θ + Y') = y' + ta' • F'.fl.z - Y' := by abel
    rw [e]; exact h2
  · have e : θ + Y - (θ + Y') = Y - Y' := by abel
    rw [e]
    exact d_lp_mono P (le_trans le_sup_left le_sup_left) hu
end Formalism.MainNotions.LatticeGluingRadicals
