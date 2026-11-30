-- Prove2me | solution 1 for GlobalTheory.Triple.IsTripleOf.hecke_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:32:09.922419+00:00
-- url     : https://prove2.me/submissions/c045f9d6-b2f3-464f-a11a-0a0567fd62e3

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_42.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffProdOneSubCMulX
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
import Definitions.hex_1d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfIsOfFinOrderOfCharpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction.Gen
open Formalism.L2.Host (HChar CharFrame)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE)
open GlobalTheory.TripleGal (UnrRho HkFrob)
variable {D : D7} {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {s : X.Sig i}
variable {Y : NExp D.R D.host D.what₂ D.LL0 D.nd X}
namespace GlobalTheory.Triple
namespace IsTripleOf
theorem _root_.solution (h : IsTripleOf Y) (hi : X.NonzeroIndexPlace i) (s : X.Sig i) {P : PlE D.host} (hS : P ∉ X.S0 i)
    (hP : IsSplitPl D.host P) {g : GalE D} (hF : IsFrob (F := D.host.E) (D.nd.plOm.1 P) (normV P) g⁻¹) :
    ∑ k ∈ Finset.range (D.R.r + 1), monomial k ((-1 : X.O i) ^ k * ((normV P : ℕ) : X.O i) ^ (k * (k - 1) / 2) *
      X.hEig i s k P) = (matW s g).charpolyRev.map (algebraMap (X.O0 i) (X.O i)) := by
  have hd : ((matW s g).charpolyRev.map (algebraMap (X.O0 i) (X.O i))).natDegree < D.R.r + 1 := by
    rw [← Matrix.reverse_charpoly, Nat.lt_succ_iff]
    exact natDegree_map_le.trans ((reverse_natDegree_le _).trans
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]))
  rw [as_sum_range' _ _ hd]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h.hkFrob hi s P hS hP g hF k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), coeff_map, matW_eq]
end IsTripleOf
end GlobalTheory.Triple
