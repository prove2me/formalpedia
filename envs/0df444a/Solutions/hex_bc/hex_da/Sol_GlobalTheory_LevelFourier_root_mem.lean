-- Prove2me | solution 1 for GlobalTheory.LevelFourier.root_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:27:45.652315+00:00
-- url     : https://prove2.me/submissions/4eaff1fe-00be-4675-8b49-8f0d235cd9c8

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_56.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerImagesOrthogonalDisjointSplitSupport
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumPairUniformLevelBound
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_PlaceModel_symplO_add_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelFourier
namespace GlobalTheory.LevelFourier
theorem _root_.solution {D : D7} {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {M : ℕ} (hM : M ≠ 0) {O : Subring ℂ} (hz : zeta M ∈ O)
    {t y : WO S T} (ht : t ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
    (hy : M • y ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True) :
    ψ (symplO S T t y) ^ M = 1 ∧ ψ (symplO S T t y) ∈ O := by
  have h1 : ψ (symplO S T t y) ^ M = 1 := by
    have e1 : symplO S T t (M • y) = M • symplO S T t y :=
      (AddMonoidHom.mk' (symplO S T t) (GlobalTheory.PlaceModel.symplO_add_right S T t)).map_nsmul M y
    rw [← AddChar.map_nsmul_eq_pow, ← e1]
    exact GlobalTheory.LatVac.char_sympl_eq_one hψ hS hT ht hy
  refine ⟨h1, ?_⟩
  haveI : NeZero M := ⟨hM⟩
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp M hM).eq_pow_of_pow_eq_one h1
  rw [← hi]
  exact Subring.pow_mem _ hz i
end GlobalTheory.LevelFourier
