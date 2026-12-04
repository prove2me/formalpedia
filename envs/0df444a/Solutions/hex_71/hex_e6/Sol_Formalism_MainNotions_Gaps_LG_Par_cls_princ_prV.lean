-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.cls_princ_prV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:37.194381+00:00
-- url     : https://prove2.me/submissions/8556932a-5beb-40de-92dd-526bbef298f3

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_c7.hex_55.Thm_Formalism_MainNotions_Gaps_LG_cls_princ_map
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int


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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin k) 𝒜)
    (hg : g ∈ princ (n := Fin k) (𝒮).subtype (Ideal.span {((m : ℕ) : 𝒮)})) :
    bc (prV (E := E) v) g ∈ princ (n := Fin k) (intV E v).subtype (Ideal.span {((m : ℕ) : intV E v)}) := by
  let ψ0 : 𝒮 →+* intV E v :=
    ((prV (E := E) v).comp (𝒮).subtype).codRestrict (intV E v) (fun x => afsplit_prV_int (E := E) v (x : 𝒜) x.2)
  refine cls_princ_map (𝒮).subtype _ (intV E v).subtype _ _ ψ0 (fun x => rfl) ?_ g hg
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _
end Formalism.MainNotions.Gaps.LG.Par
