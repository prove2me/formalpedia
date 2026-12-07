-- Prove2me | solution 1 for GlobalTheory.HSChoice.EtaleSection.etale_of_algebraEtale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:06:58.347672+00:00
-- url     : https://prove2.me/submissions/0eff63df-071d-40c6-81ed-42d4f1d52da1

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_3a.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TopSelfEqLengthOfSmooth_5266c0695389b5e2
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFinrankLeCardAlgHomAlgebraicClosureStatement
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvdPowOfZeros
import Definitions.hex_b8.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NullstellensatzPointOfSystem
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqIsoSpecComp
import Theorems.hex_4c.hex_e6.Thm_GlobalTheory_HSChoice_EtaleSection_exists_eq_isoSpec_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.HSChoice GlobalTheory.HSChoice.EtaleSection
namespace GlobalTheory.HSChoice.EtaleSection
theorem _root_.solution {k : Type} [Field k] (S : LinSys k) (I : S.Y.IdealSheafData) (hI : S.IsFiniteSub I) :
    letI := algebraΓOfHom (I.subschemeι ≫ S.str)
    Algebra.Etale k Γ(I.subscheme, ⊤) → Etale (I.subschemeι ≫ S.str) := by
  letI := algebraΓOfHom (I.subschemeι ≫ S.str)
  intro h
  haveI : IsFinite (I.subschemeι ≫ S.str) := hI
  haveI : IsAffine I.subscheme := isAffine_of_isAffineHom (I.subschemeι ≫ S.str)
  obtain ⟨a, ha, he⟩ := exists_eq_isoSpec_comp (I.subschemeι ≫ S.str)
  have h2 : Etale (Spec.map a) := by
    refine HasRingHomProperty.Spec_iff.mpr ?_
    rw [ha]
    exact (RingHom.etale_algebraMap (R := k) (S := Γ(I.subscheme, ⊤))).mpr h
  rw [he]
  infer_instance
end GlobalTheory.HSChoice.EtaleSection
