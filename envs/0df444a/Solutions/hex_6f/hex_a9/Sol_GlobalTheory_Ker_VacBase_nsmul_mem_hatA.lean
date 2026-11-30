-- Prove2me | solution 1 for GlobalTheory.Ker.VacBase.nsmul_mem_hatA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:00:51.072129+00:00
-- url     : https://prove2.me/submissions/f28e16e1-f2c1-4c38-9c2f-1524ede9dd78

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NsmulMemHatA
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.VacBase
namespace GlobalTheory.Ker.VacBase
theorem _root_.solution {D : D7} (S T : HSp D) (Λ : Lt D.host.E S.rank) (L L' : Lt D.host.E T.rank) (N : ℕ)
    (h : ∀ v ∈ L, N • v ∈ L') : ∀ u ∈ hatA S T (tens Λ L), N • u ∈ hatA S T (tens Λ L') := by
  have h1 : tens Λ L ≤ (tens Λ L').comap (nsmulAddMonoidHom N) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨v, hv, u, hu, rfl⟩
    exact AddSubgroup.subset_closure ⟨v, hv, N • u, h u hu, (map_nsmul (LatTens.vmv v) N u).symm⟩
  have h2 : hatA S T (tens Λ L) ≤ (hatA S T (tens Λ L')).comap (nsmulAddMonoidHom N) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨α, hα, y, hy, rfl⟩
    exact AddSubgroup.subset_closure ⟨α, hα, N • y, h1 hy, (map_nsmul (LatTens.gen S T α) N y).symm⟩
  exact fun u hu => h2 hu
end GlobalTheory.Ker.VacBase
