-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.LbV_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:07:31.101303+00:00
-- url     : https://prove2.me/submissions/a480b494-4134-4aae-8317-a0012353f791

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
open Formalism.MainNotions.Gaps.LG.Par
variable {k : ℕ} (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (hInt : ∀ x ∈ P.Lb, ∀ i, x i ∈ intOE E) (v : HeightOneSpectrum (𝓞 F))
    (z : Fin k → E ⊗[F] v.adicCompletion F) (hz : z ∈ P.LbV v) : ∀ i, z i ∈ intV E v := by
  refine Submodule.span_induction (p := fun z _ => ∀ i, z i ∈ intV E v) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, ha, rfl⟩ i
    exact Subring.subset_closure (Or.inl ⟨⟨a i, hInt a ha i⟩, rfl⟩)
  · intro i; exact zero_mem _
  · intro x y _ _ hx hy i; exact add_mem (hx i) (hy i)
  · intro s x _ hx i; exact mul_mem s.2 (hx i)
end Formalism.MainNotions.Gaps.LG.Par
