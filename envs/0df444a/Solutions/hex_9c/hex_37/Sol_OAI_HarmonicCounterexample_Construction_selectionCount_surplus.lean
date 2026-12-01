-- Prove2me | solution 1 for OAI.HarmonicCounterexample.Construction.selectionCount_surplus
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T01:52:53.857454+00:00
-- url     : https://prove2.me/submissions/622938dc-a56e-4496-b6c4-f991005a9d27

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_5d.hex_aa.Def_HarmonicDimensionComparison
import Definitions.hex_19.hex_df.Def_OAIQ534HG005

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Counting
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Certificate

lemma block0_count : (block0.map GroupCertificate.count).sum = 139062197437581973435478226938308547847283459845983412120 := by
  norm_num [block0,group49964,group49965,group49966,group49967,group49968,group49969,group49970,group49971,group49972,group49973]

lemma block1_count : (block1.map GroupCertificate.count).sum = 134189318573910639171767305502701759504224960515707671508 := by
  norm_num [block1,group49974,group49975,group49976,group49977,group49978,group49979,group49980,group49981,group49982,group49983]

lemma block2_count : (block2.map GroupCertificate.count).sum = 89679381593658382387289553249083634058495437460952893084 := by
  norm_num [block2,group49984,group49985,group49986,group49987,group49988,group49989,group49990,group49991,group49992,group49993]

lemma block3_count : (block3.map GroupCertificate.count).sum = 57049845347467795023822856089133713315760814299446655980 := by
  norm_num [block3,group49994,group49995,group49996,group49997,group49998,group49999,group50000,group50001,group50002,group50003]

lemma block4_count : (block4.map GroupCertificate.count).sum = 37071337613981218857449207138065660234803886282886791752 := by
  norm_num [block4,group50004,group50005,group50006,group50007,group50008,group50009,group50010,group50011,group50012,group50013]

lemma block5_count : (block5.map GroupCertificate.count).sum = 24152381951265346863073350156763153376899420113793916522 := by
  norm_num [block5,group50014,group50015,group50016,group50017,group50018,group50019,group50020,group50021,group50022,group50023]

lemma block6_count : (block6.map GroupCertificate.count).sum = 15639018778830337268379663493002709965843966731348741968 := by
  norm_num [block6,group50024,group50025,group50026,group50027,group50028,group50029,group50030,group50031,group50032,group50033]

lemma block7_count : (block7.map GroupCertificate.count).sum = 10006848939982029019063638662373643518269065189531058528 := by
  norm_num [block7,group50034,group50035,group50036,group50037,group50038,group50039,group50040,group50041,group50042,group50043]

lemma block8_count : (block8.map GroupCertificate.count).sum = 6298273988808880305079989225302897708298325518471466146 := by
  norm_num [block8,group50044,group50045,group50046,group50047,group50048,group50049,group50050,group50051,group50052,group50053]

lemma block9_count : (block9.map GroupCertificate.count).sum = 3882095110523435431963295481351466677385148818336980492 := by
  norm_num [block9,group50054,group50055,group50056,group50057,group50058,group50059,group50060,group50061,group50062,group50063]

lemma block10_count : (block10.map GroupCertificate.count).sum = 2333250581742853842888089876075505829903825871102386506 := by
  norm_num [block10,group50064,group50065,group50066,group50067,group50068,group50069,group50070,group50071,group50072,group50073]

lemma block11_count : (block11.map GroupCertificate.count).sum = 1360499343747770582660211644456775002345048510817523626 := by
  norm_num [block11,group50074,group50075,group50076,group50077,group50078,group50079,group50080,group50081,group50082,group50083]

lemma block12_count : (block12.map GroupCertificate.count).sum = 765289820950599513587968071473716611720439826782748526 := by
  norm_num [block12,group50084,group50085,group50086,group50087,group50088,group50089,group50090,group50091,group50092,group50093]

lemma block13_count : (block13.map GroupCertificate.count).sum = 412472722921134885790620416731902031534643753542805968 := by
  norm_num [block13,group50094,group50095,group50096,group50097,group50098,group50099,group50100,group50101,group50102,group50103]

lemma block14_count : (block14.map GroupCertificate.count).sum = 211155468923911358655854167562692838748895397797032862 := by
  norm_num [block14,group50104,group50105,group50106,group50107,group50108,group50109,group50110,group50111,group50112,group50113]

lemma block15_count : (block15.map GroupCertificate.count).sum = 101591210238447604898091861534022176318845372526171672 := by
  norm_num [block15,group50114,group50115,group50116,group50117,group50118,group50119,group50120,group50121,group50122,group50123]

lemma block16_count : (block16.map GroupCertificate.count).sum = 45250204384589483583222482425992569177348537965985476 := by
  norm_num [block16,group50124,group50125,group50126,group50127,group50128,group50129,group50130,group50131,group50132,group50133]

lemma block17_count : (block17.map GroupCertificate.count).sum = 18298735447046267322788718074238294378340792505782132 := by
  norm_num [block17,group50134,group50135,group50136,group50137,group50138,group50139,group50140,group50141,group50142,group50143]

lemma block18_count : (block18.map GroupCertificate.count).sum = 6537757635715507781283466054879403398304033736952446 := by
  norm_num [block18,group50144,group50145,group50146,group50147,group50148,group50149,group50150,group50151,group50152,group50153]

lemma block19_count : (block19.map GroupCertificate.count).sum = 1977168267898825685074881238006389874907763616240876 := by
  norm_num [block19,group50154,group50155,group50156,group50157,group50158,group50159,group50160,group50161,group50162,group50163]

lemma block20_count : (block20.map GroupCertificate.count).sum = 474539357897454154260866139394976163732927766031904 := by
  norm_num [block20,group50164,group50165,group50166,group50167,group50168,group50169,group50170,group50171,group50172,group50173]

lemma block21_count : (block21.map GroupCertificate.count).sum = 80825290356951528958042154677118032948033524975756 := by
  norm_num [block21,group50174,group50175,group50176,group50177,group50178,group50179,group50180,group50181,group50182,group50183]

lemma block22_count : (block22.map GroupCertificate.count).sum = 7865330721902373348763761869181086198919568249246 := by
  norm_num [block22,group50184,group50185,group50186,group50187,group50188,group50189,group50190,group50191,group50192,group50193]

lemma block23_count : (block23.map GroupCertificate.count).sum = 268356573612279369078258815011590492221070620832 := by
  norm_num [block23,group50194,group50195,group50196,group50197,group50198,group50199,group50200,group50201,group50202,group50203]

lemma block24_count : (block24.map GroupCertificate.count).sum = 640906888240582637410680371292619608447515192 := by
  norm_num [block24,group50204,group50205,group50206,group50207,group50208,group50209,group50210,group50211,group50212]

lemma superblock0_count : (superblock0.map GroupCertificate.count).sum = 457052080566600008875807148917293314960568558404977424444 := by
  rw [superblock0]
  simp only [List.map_append,List.sum_append,block0_count,block1_count,block2_count,block3_count,block4_count]

lemma superblock1_count : (superblock1.map GroupCertificate.count).sum = 59978618769410028887559937018793871246695926371482163656 := by
  rw [superblock1]
  simp only [List.map_append,List.sum_append,block5_count,block6_count,block7_count,block8_count,block9_count]

lemma superblock2_count : (superblock2.map GroupCertificate.count).sum = 5082667938286270183582744176300592314252853360042497488 := by
  rw [superblock2]
  simp only [List.map_append,List.sum_append,block10_count,block11_count,block12_count,block13_count,block14_count]

lemma superblock3_count : (superblock3.map GroupCertificate.count).sum = 173655075973697689270461409327138833147746500351132602 := by
  rw [superblock3]
  simp only [List.map_append,List.sum_append,block15_count,block16_count,block17_count,block18_count,block19_count]

lemma superblock4_count : (superblock4.map GroupCertificate.count).sum = 563498976456808576519387725436658165991710377392930 := by
  rw [superblock4]
  simp only [List.map_append,List.sum_append,block20_count,block21_count,block22_count,block23_count,block24_count]

lemma selectedGroups_count : (selectedGroups.map GroupCertificate.count).sum = 522287585849246462444796810909440354012831076347230611120 := by
  rw [selectedGroups]
  simp only [List.map_append,List.sum_append,superblock0_count,superblock1_count,superblock2_count,superblock3_count,superblock4_count]

lemma low_full_count : binomRat (49963+15) 15+binomRat (49963+14) 15-17 = 46263212779662287120769028218618902818698920884331860462663 := by
  norm_num [binomRat]

lemma euclidean_count : binomRat (50000+15) 15+binomRat (50000+14) 15 = 46779709349146362239266126538609505511855492134986686636251 := by
  norm_num [binomRat]

lemma strict_surplus : binomRat (50000+15) 15+binomRat (50000+14) 15 <
    binomRat (49963+15) 15+binomRat (49963+14) 15-17 +
    ((selectedGroups.map GroupCertificate.count).sum:ℚ) := by
  rw [euclidean_count,low_full_count,selectedGroups_count]
  norm_num

end HarmonicCounterexample.Certificate

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SpectralSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Certificate
open scoped BigOperators

lemma list_sum_getElem {α:Type*} (l:List α) (N:ℕ) (h:l.length=N) (f:α→ℕ) :
    (∑i:Fin N,f (l[i.val]'(by rw [h];exact i.isLt)))=(l.map f).sum := by
  subst N
  rw [← List.sum_ofFn]
  congr 1
  change List.ofFn (f ∘ (fun i:Fin l.length=>l[i.val]))=List.map f l
  rw [← List.map_ofFn,List.ofFn_getElem]

lemma selectedGroup_count_sum : (∑i:Fin 249,(selectedGroup i).count)=
    (selectedGroups.map GroupCertificate.count).sum :=
  list_sum_getElem selectedGroups 249 selectedGroups_length GroupCertificate.count

end HarmonicCounterexample.Certificate

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular Certificate
open scoped BigOperators

lemma dim_exact (l:ℕ) : Module.finrank ℝ (H l)=(l+16).choose 14+(l+15).choose 14 := by
  rw [← (Control.realCartesianHarmonic (l+2)).finrank_eq,
    ComplexAngular.realHarmonicSpace_finrank,ComplexAngular.harmonicSpace_finrank_sixteen]

lemma low_count_formula (m:ℕ) : (∑l∈Finset.range m,Module.finrank ℝ (H l))+17=
    (m+16).choose 15+(m+15).choose 15 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ,dim_exact]
    have h1 := Nat.choose_succ_succ (m+16) 14
    have h2 := Nat.choose_succ_succ (m+15) 14
    norm_num only [Nat.succ_eq_add_one,Nat.add_assoc] at h1 h2 ⊢
    omega


end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Certificate
open scoped BigOperators

lemma selectionCount_low (l:Fin 49962) : selectionCount (l.castAdd 249)=Module.finrank ℝ (H l.val) := by
  rw [selectionCount_eq,selectionCountFormula,dite_eq_left (by simp)]
  rfl

lemma selectionCount_high (i:Fin 249) : selectionCount (i.natAdd 49962)=(selectedGroup i).count := by
  rw [selectionCount_eq,selectionCountFormula,dite_eq_right (by simp only [Fin.val_natAdd];omega)]
  apply congrArg (fun i:Fin 249=>(selectedGroup i).count)
  apply Fin.ext
  simp only [Fin.val_natAdd,Nat.add_sub_cancel_left]


lemma fin_sum_blocks {n m:ℕ} (f:Fin (n+m)→ℕ) (a:Fin n→ℕ) (b:Fin m→ℕ)
    (ha:∀i,f (i.castAdd m)=a i) (hb:∀i,f (i.natAdd n)=b i) :
    (∑i,f i)=(∑i,a i)+(∑i,b i) := by
  rw [Fin.sum_univ_add]
  exact congrArg₂ Nat.add (Finset.sum_congr rfl (fun i _=>ha i))
    (Finset.sum_congr rfl (fun i _=>hb i))

lemma large_sum_blocks (f:Fin L→ℕ) (a:Fin 49962→ℕ) (b:Fin 249→ℕ)
    (ha:∀i,f (i.castAdd 249)=a i) (hb:∀i,f (i.natAdd 49962)=b i) :
    (∑i,f i)=(∑i,a i)+(∑i,b i) :=
  fin_sum_blocks (n:=49962) (m:=249) f a b ha hb

lemma large_raw_split (f:Fin L→ℕ) : (∑l:Fin L,f l)=
    (∑l:Fin 49962,f (l.castAdd 249))+(∑i:Fin 249,f (i.natAdd 49962)) :=
  large_sum_blocks f _ _ (fun _=>rfl) (fun _=>rfl)

lemma selectionCount_raw_split : (∑l:Fin L,selectionCount l)=
    (∑l:Fin 49962,selectionCount (l.castAdd 249))+(∑i:Fin 249,selectionCount (i.natAdd 49962)) :=
  large_raw_split selectionCount

lemma selectionCount_low_sum : (∑l:Fin 49962,selectionCount (l.castAdd 249))=
    ∑l:Fin 49962,Module.finrank ℝ (H l.val) :=
  Finset.sum_congr rfl (fun l _=>selectionCount_low l)

lemma selectionCount_high_sum : (∑i:Fin 249,selectionCount (i.natAdd 49962))=
    ∑i:Fin 249,(selectedGroup i).count :=
  Finset.sum_congr rfl (fun i _=>selectionCount_high i)

lemma selectionCount_split : (∑l:Fin L,selectionCount l)=
    (∑l:Fin 49962,Module.finrank ℝ (H l.val))+(∑i:Fin 249,(selectedGroup i).count) :=
  by
  rw [selectionCount_raw_split,selectionCount_low_sum,selectionCount_high_sum]

lemma selectionCount_sum : (∑l:Fin L,selectionCount l)=
    (∑l∈Finset.range 49962,Module.finrank ℝ (H l))+
      (selectedGroups.map GroupCertificate.count).sum :=
  by
  rw [selectionCount_split,selectedGroup_count_sum,Fin.sum_univ_eq_sum_range (fun l=>Module.finrank ℝ (H l)) 49962]

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Certificate
open scoped BigOperators

lemma euclideanDimension_sixteen (k:ℕ) (hk:1≤k) :
    euclideanDimension 16 k=(k+15).choose 15+(k+14).choose 15 := by
  unfold euclideanDimension
  rw [←Nat.choose_symm (by omega : k≤16+k-1),
    ←Nat.choose_symm (by omega : k-1≤16+k-2)]
  congr 1 <;> congr 1 <;> omega

lemma binomRat_add_nat (n a k:ℕ) : binomRat ((n:ℚ)+a) k=((n+a).choose k:ℚ) := by
  rw [←Nat.cast_add,binomRat_nat]

lemma certificate_transport {k m lo s:ℕ}
    (hlo:lo+17=(m+15).choose 15+(m+14).choose 15)
    (hs:binomRat ((k:ℚ)+15) 15+binomRat ((k:ℚ)+14) 15 <
      binomRat ((m:ℚ)+15) 15+binomRat ((m:ℚ)+14) 15-17+(s:ℚ)) :
    (k+15).choose 15+(k+14).choose 15<lo+s := by
  have h15 (a:ℕ) : binomRat ((a:ℚ)+15) 15=((a+15).choose 15:ℚ) :=
    binomRat_add_nat a 15 15
  have h14 (a:ℕ) : binomRat ((a:ℚ)+14) 15=((a+14).choose 15:ℚ) :=
    binomRat_add_nat a 14 15
  rw [h15,h14,h15,h14] at hs
  have hq : (lo:ℚ)+17=((m+15).choose 15:ℚ)+((m+14).choose 15:ℚ) := by
    exact_mod_cast hlo
  have h : ((k+15).choose 15:ℚ)+((k+14).choose 15:ℚ)<(lo:ℚ)+(s:ℚ) := by linarith
  exact_mod_cast h

lemma selectionCount_surplus_oai : euclideanDimension 16 50000 < ∑l:Fin L,selectionCount l := by
  rw [selectionCount_sum,euclideanDimension_sixteen 50000 (by norm_num)]
  apply certificate_transport (m:=49963)
  · rw [show (49963:ℕ)+15=49962+16 by norm_num,
      show (49963:ℕ)+14=49962+15 by norm_num]
    exact low_count_formula 49962
  · exact strict_surplus

end HarmonicCounterexample.Construction

end

end OAI
end

theorem solution : type_of% @OAI.HarmonicCounterexample.Construction.selectionCount_surplus_oai := @OAI.HarmonicCounterexample.Construction.selectionCount_surplus_oai
