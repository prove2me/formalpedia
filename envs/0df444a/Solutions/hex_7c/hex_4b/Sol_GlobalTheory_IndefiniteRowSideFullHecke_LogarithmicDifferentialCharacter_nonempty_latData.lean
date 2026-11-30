-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.nonempty_latData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:33.053031+00:00
-- url     : https://prove2.me/submissions/02cfd0e2-8d48-4091-92a9-1be24f3af871

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Theorems.hex_fd.hex_47.Thm_GlobalTheory_PureType_lat_eq_top
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
theorem _root_.solution {D D' : Datum H} (hp : D.p = 1) (hq : D.q = 0) (h' : D'.p = 0 ∧ D'.q = 1) {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (hty : IsTypeFn H 1 0 ty) {Pe : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty Pe) :
    Nonempty (LatData hP 1) := by
  have he : IsEmpty (Fin D.q) := hq ▸ inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨⟨fun b => match b with | true => D | false => D', ⟨hp, hq⟩, h',
    fun j => match j with | .inl _ => LinearMap.id | .inr k => he.elim k, fun _ => 1, ?_, ?_, ?_, le_rfl, by simp⟩⟩
  · rintro (j | k) a
    · show _ ∈ PureType.lat hP H.rt0
      rw [PureType.lat_eq_top hP hty]; trivial
    · exact he.elim k
  · rintro (j | k) a b
    · rw [one_smul]; rfl
    · exact he.elim k
  · intro x
    refine ⟨1, one_pos, Submodule.mem_iSup_of_mem (.inl ⟨0, by omega⟩) ⟨x, (one_smul _ x).symm⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
