-- Prove2me | solution 1 for Formalism.L2.Col.rll_idS_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:31:21.424573+00:00
-- url     : https://prove2.me/submissions/c7307493-9fd3-45d0-a8b7-afa81b1696e7

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_e6.Thm_Formalism_L2_Col_rll_mem_idS_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E))
  (H : Subgroup (GLG E n SG)) {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {t : Formalism.L2.Herm.intAf F E} (ht : ∀ P ∈ ST, resS F P t = 0) :
    ∃ s : Formalism.L2.Herm.intAf F E, t = Formalism.L2.DIV.oToS F E π * s := by
  have h1 := rll_mem_idS_inf ST t ht
  have hI : (ST.inf fun P : Pl E => P.asIdeal) = Ideal.span {π} := by
    ext r
    rw [Submodule.mem_finsetInf, Ideal.mem_span_singleton]
    exact h.dvd r
  rw [hI, Formalism.L2.DIV.idS, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h1
  exact h1
end Formalism.L2.Col
