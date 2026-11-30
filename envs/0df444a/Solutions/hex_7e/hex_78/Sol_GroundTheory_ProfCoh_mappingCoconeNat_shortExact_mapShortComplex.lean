-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.shortExact_mapShortComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:20:31.474352+00:00
-- url     : https://prove2.me/submissions/9194a2eb-1227-4cb1-a66c-99fd2b1edf10

import Mathlib
import Definitions.hex_b0.hex_6e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ShiftNegOneHomologyIsoSymmHom
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' K'' L'' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {f'' : K'' ⟶ L''}
variable {S T : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution (F : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    (mapShortComplex F).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    have hSn := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS n
    have hTn := (HomologicalComplex.shortExact_iff_degreewise_shortExact T).1 hT
    have iS := (ModuleCat.mono_iff_injective _).1 hSn.mono_f
    have sS := (ModuleCat.epi_iff_surjective _).1 hSn.epi_g
    have eS := hSn.exact
    rw [ShortComplex.moduleCat_exact_iff] at eS
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro (p : S.X₂.X n × shiftNegOneX T.X₂ n) hp
      obtain ⟨x, hx⟩ := eS p.1 (congrArg Prod.fst hp)
      cases n with
      | zero => exact ⟨(x, PUnit.unit), Prod.ext hx rfl⟩
      | succ n =>
        have eT := (hTn n).exact
        rw [ShortComplex.moduleCat_exact_iff] at eT
        obtain ⟨y, hy⟩ := eT p.2 (congrArg Prod.snd hp)
        exact ⟨(x, y), Prod.ext hx hy⟩
    · refine (ModuleCat.mono_iff_injective _).2
        fun (p q : S.X₁.X n × shiftNegOneX T.X₁ n) h => Prod.ext (iS (congrArg Prod.fst h)) ?_
      cases n with
      | zero => rfl
      | succ n => exact (ModuleCat.mono_iff_injective _).1 (hTn n).mono_f (congrArg Prod.snd h)
    · refine (ModuleCat.epi_iff_surjective _).2 fun (p : S.X₃.X n × shiftNegOneX T.X₃ n) => ?_
      obtain ⟨x, hx⟩ := sS p.1
      cases n with
      | zero => exact ⟨(x, PUnit.unit), Prod.ext hx rfl⟩
      | succ n =>
        obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 (hTn n).epi_g p.2
        exact ⟨(x, y), Prod.ext hx hy⟩
end GroundTheory.ProfCoh.mappingCoconeNat
