-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:57.167497+00:00
-- url     : https://prove2.me/submissions/800750d5-94a2-44fd-88ba-8794630b8fe4

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B5_sub_69_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41747664 41747664) (.lf 40503288 50339859)) (.spT (.lf 41702381 41702381) (.lf 40483511 50280528))) (.spC (.spT (.lf 41658153 41658153) (.lf 40463734 50201458)) (.spT (.lf 41614963 41614963) (.lf 40443985 50142214)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41572794 41572794) (.lf 40424257 50082951)) (.spT (.lf 41531628 41531628) (.lf 40424257 50023736))) (.spC (.spT (.lf 41491450 41491450) (.lf 40404528 49964559)) (.spT (.lf 41452243 41452243) (.lf 40384799 49905373)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41413992 41413992) (.lf 40365147 49826727)) (.spT (.lf 41376681 41376681) (.lf 40365147 49787308))) (.spC (.spT (.lf 41340295 41340295) (.lf 40345438 49728179)) (.spT (.lf 41304820 41304820) (.lf 40345438 49669050)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41270241 41270241) (.lf 40325767 49610056)) (.spT (.lf 41236545 41236545) (.lf 40306076 49550985))) (.spC (.spT (.lf 41203717 41203717) (.lf 40306076 49511605)) (.spT (.lf 41171745 41171745) (.lf 40306076 49452534)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41140615 41140615) (.lf 40286348 49412210)) (.spT (.lf 41110315 41110315) (.lf 40286348 49353197))) (.spC (.spT (.lf 41080832 41080832) (.lf 40286348 49313855)) (.spT (.lf 41052154 41052154) (.lf 40266676 49254841)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41024270 41024270) (.lf 40266657 49215451)) (.spT (.lf 40997167 40997167) (.lf 40266657 49176128))) (.spC (.spT (.lf 40970834 40970834) (.lf 40266657 49136853)) (.spT (.lf 40945261 40945261) (.lf 40266657 49077869)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40920436 40920436) (.lf 40247005 49038325)) (.spT (.lf 40896348 40896348) (.lf 40247005 48999021))) (.spC (.spT (.lf 40872988 40872988) (.lf 40247005 48959718)) (.spT (.lf 40850345 40850345) (.lf 40247005 48920414)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_69_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40828409 40828409) (.lf 40247005 48881110)) (.spT (.lf 40807170 40807170) (.lf 40247005 48841807))) (.spC (.spT (.lf 40786620 40786620) (.lf 40247005 48802503)) (.spT (.lf 40766747 40766747) (.lf 40266657 48763199)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_69 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41747664 41747664) (.lf 40503288 50339859)) (.spT (.lf 41702381 41702381) (.lf 40483511 50280528))) (.spC (.spT (.lf 41658153 41658153) (.lf 40463734 50201458)) (.spT (.lf 41614963 41614963) (.lf 40443985 50142214)))) (.spC (.spC (.spT (.lf 41572794 41572794) (.lf 40424257 50082951)) (.spT (.lf 41531628 41531628) (.lf 40424257 50023736))) (.spC (.spT (.lf 41491450 41491450) (.lf 40404528 49964559)) (.spT (.lf 41452243 41452243) (.lf 40384799 49905373))))) (.spC (.spC (.spC (.spT (.lf 41413992 41413992) (.lf 40365147 49826727)) (.spT (.lf 41376681 41376681) (.lf 40365147 49787308))) (.spC (.spT (.lf 41340295 41340295) (.lf 40345438 49728179)) (.spT (.lf 41304820 41304820) (.lf 40345438 49669050)))) (.spC (.spC (.spT (.lf 41270241 41270241) (.lf 40325767 49610056)) (.spT (.lf 41236545 41236545) (.lf 40306076 49550985))) (.spC (.spT (.lf 41203717 41203717) (.lf 40306076 49511605)) (.spT (.lf 41171745 41171745) (.lf 40306076 49452534)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41140615 41140615) (.lf 40286348 49412210)) (.spT (.lf 41110315 41110315) (.lf 40286348 49353197))) (.spC (.spT (.lf 41080832 41080832) (.lf 40286348 49313855)) (.spT (.lf 41052154 41052154) (.lf 40266676 49254841)))) (.spC (.spC (.spT (.lf 41024270 41024270) (.lf 40266657 49215451)) (.spT (.lf 40997167 40997167) (.lf 40266657 49176128))) (.spC (.spT (.lf 40970834 40970834) (.lf 40266657 49136853)) (.spT (.lf 40945261 40945261) (.lf 40266657 49077869))))) (.spC (.spC (.spC (.spT (.lf 40920436 40920436) (.lf 40247005 49038325)) (.spT (.lf 40896348 40896348) (.lf 40247005 48999021))) (.spC (.spT (.lf 40872988 40872988) (.lf 40247005 48959718)) (.spT (.lf 40850345 40850345) (.lf 40247005 48920414)))) (.spC (.spC (.spT (.lf 40828409 40828409) (.lf 40247005 48881110)) (.spT (.lf 40807170 40807170) (.lf 40247005 48841807))) (.spC (.spT (.lf 40786620 40786620) (.lf 40247005 48802503)) (.spT (.lf 40766747 40766747) (.lf 40266657 48763199))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B5_sub_69_p0 c4_B5_sub_69_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B5_sub_69_p2 c4_B5_sub_69_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B5_sub_69_p4 c4_B5_sub_69_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B5_sub_69_p6 c4_B5_sub_69_p7)))

private theorem c4_B5_sub_70_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60591647 77753298) (.lf 69871448 89762453)) (.spT (.lf 60502976 77430036) (.lf 69769197 89421617))) (.spC (.spT (.lf 60443920 77169338) (.lf 69701097 89149214)) (.spT (.lf 60355422 76914741) (.lf 69599045 88877077)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60325764 76648016) (.lf 69564845 88604474)) (.spT (.lf 60266910 76388209) (.lf 69496977 88333002))) (.spC (.spT (.lf 60208113 76162688) (.lf 69429175 88095827)) (.spT (.lf 60178714 75931208) (.lf 69395274 87858521)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60149889 75735261) (.lf 69362034 87656861)) (.spT (.lf 60120519 75537873) (.lf 69328166 87453652))) (.spC (.spT (.lf 60091206 75340771) (.lf 69294363 87250740)) (.spT (.lf 60061864 75143576) (.lf 69260528 87047729)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59791344 74974873) (.lf 69260561 86879032)) (.spT (.lf 59791344 74805780) (.lf 69260561 86709939))) (.spC (.spT (.lf 59762163 74642612) (.lf 69226759 86540961)) (.spT (.lf 59791344 74501594) (.lf 69260561 86405753)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p4 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59791230 74335918) (.lf 69260430 86240055)) (.spT (.lf 59791230 74200644) (.lf 69260430 86104780))) (.spC (.spT (.lf 59791216 74065406) (.lf 69260413 85969539)) (.spT (.lf 59820425 73924250) (.lf 69294248 85834199)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p5 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59714257 73816758) (.lf 69328116 85732528)) (.spT (.lf 59743414 73709385) (.lf 69361968 85630973))) (.spC (.spT (.lf 59743371 73607839) (.lf 69361918 85529418)) (.spT (.lf 59666166 73358877) (.lf 69429721 85427715)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p6 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59830758 73387307) (.lf 69463374 85326325)) (.spT (.lf 59724250 73279672) (.lf 69497309 85224522))) (.spC (.spT (.lf 59782617 73200014) (.lf 69565227 85156538)) (.spT (.lf 59811822 73126205) (.lf 69599211 85088570)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_70_p7 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59870146 73046523) (.lf 69667079 85020552)) (.spT (.lf 59928642 72966756) (.lf 69735147 84952484))) (.spC (.spT (.lf 59987194 72886911) (.lf 69803281 84884350)) (.spT (.lf 60045804 72841089) (.lf 69871481 84850250)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_70 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60591647 77753298) (.lf 69871448 89762453)) (.spT (.lf 60502976 77430036) (.lf 69769197 89421617))) (.spC (.spT (.lf 60443920 77169338) (.lf 69701097 89149214)) (.spT (.lf 60355422 76914741) (.lf 69599045 88877077)))) (.spC (.spC (.spT (.lf 60325764 76648016) (.lf 69564845 88604474)) (.spT (.lf 60266910 76388209) (.lf 69496977 88333002))) (.spC (.spT (.lf 60208113 76162688) (.lf 69429175 88095827)) (.spT (.lf 60178714 75931208) (.lf 69395274 87858521))))) (.spC (.spC (.spC (.spT (.lf 60149889 75735261) (.lf 69362034 87656861)) (.spT (.lf 60120519 75537873) (.lf 69328166 87453652))) (.spC (.spT (.lf 60091206 75340771) (.lf 69294363 87250740)) (.spT (.lf 60061864 75143576) (.lf 69260528 87047729)))) (.spC (.spC (.spT (.lf 59791344 74974873) (.lf 69260561 86879032)) (.spT (.lf 59791344 74805780) (.lf 69260561 86709939))) (.spC (.spT (.lf 59762163 74642612) (.lf 69226759 86540961)) (.spT (.lf 59791344 74501594) (.lf 69260561 86405753)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59791230 74335918) (.lf 69260430 86240055)) (.spT (.lf 59791230 74200644) (.lf 69260430 86104780))) (.spC (.spT (.lf 59791216 74065406) (.lf 69260413 85969539)) (.spT (.lf 59820425 73924250) (.lf 69294248 85834199)))) (.spC (.spC (.spT (.lf 59714257 73816758) (.lf 69328116 85732528)) (.spT (.lf 59743414 73709385) (.lf 69361968 85630973))) (.spC (.spT (.lf 59743371 73607839) (.lf 69361918 85529418)) (.spT (.lf 59666166 73358877) (.lf 69429721 85427715))))) (.spC (.spC (.spC (.spT (.lf 59830758 73387307) (.lf 69463374 85326325)) (.spT (.lf 59724250 73279672) (.lf 69497309 85224522))) (.spC (.spT (.lf 59782617 73200014) (.lf 69565227 85156538)) (.spT (.lf 59811822 73126205) (.lf 69599211 85088570)))) (.spC (.spC (.spT (.lf 59870146 73046523) (.lf 69667079 85020552)) (.spT (.lf 59928642 72966756) (.lf 69735147 84952484))) (.spC (.spT (.lf 59987194 72886911) (.lf 69803281 84884350)) (.spT (.lf 60045804 72841089) (.lf 69871481 84850250))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B5_sub_70_p0 c4_B5_sub_70_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B5_sub_70_p2 c4_B5_sub_70_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B5_sub_70_p4 c4_B5_sub_70_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B5_sub_70_p6 c4_B5_sub_70_p7)))

private theorem c4_B5_sub_71_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107307903 138318869) (.lf 126012951 162438535)) (.spT (.lf 107203213 137543294) (.lf 125890011 161639429))) (.spC (.spT (.lf 107203213 136867127) (.lf 125890011 160963262)) (.spT (.lf 107203213 136252430) (.lf 125890011 160348564)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_71_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107202906 135638761) (.lf 125889651 159734827)) (.spT (.lf 107307699 135184499) (.lf 126012710 159304120))) (.spC (.spT (.lf 107412491 134729877) (.lf 126135770 158873051)) (.spT (.lf 107128805 134312776) (.lf 126382369 158503152)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_71_p2 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107228945 133919878) (.lf 126500507 158132865)) (.spT (.lf 107438581 133625227) (.lf 126747820 157885552))) (.spC (.spT (.lf 107648628 133330001) (.lf 126995616 157637756)) (.spT (.lf 107911699 133581676) (.lf 127305967 157451545)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_71_p3 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108175291 133335636) (.lf 127616933 157263811)) (.spT (.lf 108439649 133152413) (.lf 127928802 157139063))) (.spC (.spT (.lf 108757810 133019479) (.lf 128304145 157076506)) (.spT (.lf 109076904 132886156) (.lf 128680587 157013766)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_71 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 107307903 138318869) (.lf 126012951 162438535)) (.spT (.lf 107203213 137543294) (.lf 125890011 161639429))) (.spC (.spT (.lf 107203213 136867127) (.lf 125890011 160963262)) (.spT (.lf 107203213 136252430) (.lf 125890011 160348564)))) (.spC (.spC (.spT (.lf 107202906 135638761) (.lf 125889651 159734827)) (.spT (.lf 107307699 135184499) (.lf 126012710 159304120))) (.spC (.spT (.lf 107412491 134729877) (.lf 126135770 158873051)) (.spT (.lf 107128805 134312776) (.lf 126382369 158503152))))) (.spC (.spC (.spC (.spT (.lf 107228945 133919878) (.lf 126500507 158132865)) (.spT (.lf 107438581 133625227) (.lf 126747820 157885552))) (.spC (.spT (.lf 107648628 133330001) (.lf 126995616 157637756)) (.spT (.lf 107911699 133581676) (.lf 127305967 157451545)))) (.spC (.spC (.spT (.lf 108175291 133335636) (.lf 127616933 157263811)) (.spT (.lf 108439649 133152413) (.lf 127928802 157139063))) (.spC (.spT (.lf 108757810 133019479) (.lf 128304145 157076506)) (.spT (.lf 109076904 132886156) (.lf 128680587 157013766)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B5_sub_71_p0 c4_B5_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B5_sub_71_p2 c4_B5_sub_71_p3))

private theorem c4_B5_sub_72_p0 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 199920933 258976727) (.lf 236943328 308031400)) (.spT (.lf 200311785 257259963) (.lf 237406560 305946855))) (.spC (.spT (.lf 200898064 255958927) (.lf 238101409 304323276)) (.spT (.lf 201586071 254978562) (.lf 238916824 303041908)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_72_p1 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 202462447 254412975) (.lf 239955493 302216609)) (.spT (.lf 203652237 253662013) (.lf 241365614 301746569))) (.spC (.spT (.lf 204950047 253118023) (.lf 242903759 301509007)) (.spT (.lf 206355877 253741442) (.lf 244569929 301509007)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_72 :
    evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 199920933 258976727) (.lf 236943328 308031400)) (.spT (.lf 200311785 257259963) (.lf 237406560 305946855))) (.spC (.spT (.lf 200898064 255958927) (.lf 238101409 304323276)) (.spT (.lf 201586071 254978562) (.lf 238916824 303041908)))) (.spC (.spC (.spT (.lf 202462447 254412975) (.lf 239955493 302216609)) (.spT (.lf 203652237 253662013) (.lf 241365614 301746569))) (.spC (.spT (.lf 204950047 253118023) (.lf 242903759 301509007)) (.spT (.lf 206355877 253741442) (.lf 244569929 301509007))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B5_sub_72_p0 c4_B5_sub_72_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41747664 41747664) (.lf 40503288 50339859)) (.spT (.lf 41702381 41702381) (.lf 40483511 50280528))) (.spC (.spT (.lf 41658153 41658153) (.lf 40463734 50201458)) (.spT (.lf 41614963 41614963) (.lf 40443985 50142214)))) (.spC (.spC (.spT (.lf 41572794 41572794) (.lf 40424257 50082951)) (.spT (.lf 41531628 41531628) (.lf 40424257 50023736))) (.spC (.spT (.lf 41491450 41491450) (.lf 40404528 49964559)) (.spT (.lf 41452243 41452243) (.lf 40384799 49905373))))) (.spC (.spC (.spC (.spT (.lf 41413992 41413992) (.lf 40365147 49826727)) (.spT (.lf 41376681 41376681) (.lf 40365147 49787308))) (.spC (.spT (.lf 41340295 41340295) (.lf 40345438 49728179)) (.spT (.lf 41304820 41304820) (.lf 40345438 49669050)))) (.spC (.spC (.spT (.lf 41270241 41270241) (.lf 40325767 49610056)) (.spT (.lf 41236545 41236545) (.lf 40306076 49550985))) (.spC (.spT (.lf 41203717 41203717) (.lf 40306076 49511605)) (.spT (.lf 41171745 41171745) (.lf 40306076 49452534)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41140615 41140615) (.lf 40286348 49412210)) (.spT (.lf 41110315 41110315) (.lf 40286348 49353197))) (.spC (.spT (.lf 41080832 41080832) (.lf 40286348 49313855)) (.spT (.lf 41052154 41052154) (.lf 40266676 49254841)))) (.spC (.spC (.spT (.lf 41024270 41024270) (.lf 40266657 49215451)) (.spT (.lf 40997167 40997167) (.lf 40266657 49176128))) (.spC (.spT (.lf 40970834 40970834) (.lf 40266657 49136853)) (.spT (.lf 40945261 40945261) (.lf 40266657 49077869))))) (.spC (.spC (.spC (.spT (.lf 40920436 40920436) (.lf 40247005 49038325)) (.spT (.lf 40896348 40896348) (.lf 40247005 48999021))) (.spC (.spT (.lf 40872988 40872988) (.lf 40247005 48959718)) (.spT (.lf 40850345 40850345) (.lf 40247005 48920414)))) (.spC (.spC (.spT (.lf 40828409 40828409) (.lf 40247005 48881110)) (.spT (.lf 40807170 40807170) (.lf 40247005 48841807))) (.spC (.spT (.lf 40786620 40786620) (.lf 40247005 48802503)) (.spT (.lf 40766747 40766747) (.lf 40266657 48763199))))))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60591647 77753298) (.lf 69871448 89762453)) (.spT (.lf 60502976 77430036) (.lf 69769197 89421617))) (.spC (.spT (.lf 60443920 77169338) (.lf 69701097 89149214)) (.spT (.lf 60355422 76914741) (.lf 69599045 88877077)))) (.spC (.spC (.spT (.lf 60325764 76648016) (.lf 69564845 88604474)) (.spT (.lf 60266910 76388209) (.lf 69496977 88333002))) (.spC (.spT (.lf 60208113 76162688) (.lf 69429175 88095827)) (.spT (.lf 60178714 75931208) (.lf 69395274 87858521))))) (.spC (.spC (.spC (.spT (.lf 60149889 75735261) (.lf 69362034 87656861)) (.spT (.lf 60120519 75537873) (.lf 69328166 87453652))) (.spC (.spT (.lf 60091206 75340771) (.lf 69294363 87250740)) (.spT (.lf 60061864 75143576) (.lf 69260528 87047729)))) (.spC (.spC (.spT (.lf 59791344 74974873) (.lf 69260561 86879032)) (.spT (.lf 59791344 74805780) (.lf 69260561 86709939))) (.spC (.spT (.lf 59762163 74642612) (.lf 69226759 86540961)) (.spT (.lf 59791344 74501594) (.lf 69260561 86405753)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59791230 74335918) (.lf 69260430 86240055)) (.spT (.lf 59791230 74200644) (.lf 69260430 86104780))) (.spC (.spT (.lf 59791216 74065406) (.lf 69260413 85969539)) (.spT (.lf 59820425 73924250) (.lf 69294248 85834199)))) (.spC (.spC (.spT (.lf 59714257 73816758) (.lf 69328116 85732528)) (.spT (.lf 59743414 73709385) (.lf 69361968 85630973))) (.spC (.spT (.lf 59743371 73607839) (.lf 69361918 85529418)) (.spT (.lf 59666166 73358877) (.lf 69429721 85427715))))) (.spC (.spC (.spC (.spT (.lf 59830758 73387307) (.lf 69463374 85326325)) (.spT (.lf 59724250 73279672) (.lf 69497309 85224522))) (.spC (.spT (.lf 59782617 73200014) (.lf 69565227 85156538)) (.spT (.lf 59811822 73126205) (.lf 69599211 85088570)))) (.spC (.spC (.spT (.lf 59870146 73046523) (.lf 69667079 85020552)) (.spT (.lf 59928642 72966756) (.lf 69735147 84952484))) (.spC (.spT (.lf 59987194 72886911) (.lf 69803281 84884350)) (.spT (.lf 60045804 72841089) (.lf 69871481 84850250))))))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 107307903 138318869) (.lf 126012951 162438535)) (.spT (.lf 107203213 137543294) (.lf 125890011 161639429))) (.spC (.spT (.lf 107203213 136867127) (.lf 125890011 160963262)) (.spT (.lf 107203213 136252430) (.lf 125890011 160348564)))) (.spC (.spC (.spT (.lf 107202906 135638761) (.lf 125889651 159734827)) (.spT (.lf 107307699 135184499) (.lf 126012710 159304120))) (.spC (.spT (.lf 107412491 134729877) (.lf 126135770 158873051)) (.spT (.lf 107128805 134312776) (.lf 126382369 158503152))))) (.spC (.spC (.spC (.spT (.lf 107228945 133919878) (.lf 126500507 158132865)) (.spT (.lf 107438581 133625227) (.lf 126747820 157885552))) (.spC (.spT (.lf 107648628 133330001) (.lf 126995616 157637756)) (.spT (.lf 107911699 133581676) (.lf 127305967 157451545)))) (.spC (.spC (.spT (.lf 108175291 133335636) (.lf 127616933 157263811)) (.spT (.lf 108439649 133152413) (.lf 127928802 157139063))) (.spC (.spT (.lf 108757810 133019479) (.lf 128304145 157076506)) (.spT (.lf 109076904 132886156) (.lf 128680587 157013766)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 199920933 258976727) (.lf 236943328 308031400)) (.spT (.lf 200311785 257259963) (.lf 237406560 305946855))) (.spC (.spT (.lf 200898064 255958927) (.lf 238101409 304323276)) (.spT (.lf 201586071 254978562) (.lf 238916824 303041908)))) (.spC (.spC (.spT (.lf 202462447 254412975) (.lf 239955493 302216609)) (.spT (.lf 203652237 253662013) (.lf 241365614 301746569))) (.spC (.spT (.lf 204950047 253118023) (.lf 242903759 301509007)) (.spT (.lf 206355877 253741442) (.lf 244569929 301509007))))) = true) :=
  ⟨c4_B5_sub_69, c4_B5_sub_70, c4_B5_sub_71, c4_B5_sub_72⟩
