-- Prove2me | solution 1 for GlobalTheory.LatticeStabLocal.prV_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:08.935895+00:00
-- url     : https://prove2.me/submissions/fa1987fd-52e1-4743-9dbd-04875bb4c91e

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeStabLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  (N : Submodule (𝓞 E) (n → E))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.LatticeStabLocal
theorem _root_.solution [Fintype n] (v : HeightOneSpectrum (𝓞 F)) (M : Matrix n n (E ⊗[F] 𝔸))
    (u : n → E ⊗[F] 𝔸) :
    (fun i => prV (E := E) v ((M *ᵥ u) i)) =
      M.map (prV (E := E) v) *ᵥ fun i => prV (E := E) v (u i) := by
  funext i
  exact RingHom.map_mulVec _ M u i
end GlobalTheory.LatticeStabLocal
