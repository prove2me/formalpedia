-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.U_le_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:17:51.032907+00:00
-- url     : https://prove2.me/submissions/70edec53-37de-4d20-a294-6aff66bea735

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
import Theorems.hex_ef.hex_e3.Thm_Formalism_MainNotions_Gaps_LG_Par_Uloc_le
import Theorems.hex_67.hex_fb.Thm_Formalism_MainNotions_Gaps_LG_Par_U_comp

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
theorem _root_.solution (hIw : P.IwLe) (S : P.Splits) : P.U S ≤ stabGL P.Lad := by
  intro u hu x
  have hmap : ∀ v, (fun i => prV (E := E) v (((u : Matrix (Fin k) (Fin k) 𝒜) *ᵥ x) i)) =
      ((bc (prV (E := E) v) u : GL (Fin k) _) : Matrix (Fin k) (Fin k) _) *ᵥ
        (fun i => prV (E := E) v (x i)) := by
    intro v; ext i; rw [RingHom.map_mulVec]; rfl
  show (∀ v, _ ∈ P.LbV v) ↔ (∀ v, _ ∈ P.LbV v)
  refine forall_congr' fun v => ?_
  rw [hmap]
  exact P.Uloc_le hIw S v (P.U_comp S u hu v) _
end Formalism.MainNotions.Gaps.LG.Par
