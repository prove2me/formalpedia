-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:36.828991+00:00
-- url     : https://prove2.me/submissions/0d10b1dc-240a-416f-89a0-019531937d8d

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_68_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66694249 79629967) (.lf 77256687 92304892)) (.spT (.lf 65981980 78640233) (.lf 76431615 91179795))) (.spC (.spT (.lf 65108766 77563180) (.lf 75762928 90288984)) (.spT (.lf 64383233 76750610) (.lf 74918671 89334606)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63952943 76312194) (.lf 74081237 88466147)) (.spT (.lf 63331437 75710374) (.lf 73361303 87746212))) (.spC (.spT (.lf 62747288 75144727) (.lf 72684641 87069551)) (.spT (.lf 62167707 74583503) (.lf 72013271 86398181)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61391009 73714284) (.lf 71436810 85852960)) (.spT (.lf 60853800 73195389) (.lf 70811695 85227845))) (.spC (.spT (.lf 60379524 72634547) (.lf 70259809 84710452)) (.spT (.lf 59938797 72141468) (.lf 69746964 84129227)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59652824 71626883) (.lf 69414196 83557448)) (.spT (.lf 59362119 71177611) (.lf 69075920 83050034))) (.spC (.spT (.lf 59073671 70697737) (.lf 68740271 82512472)) (.spT (.lf 58709629 70274811) (.lf 68472278 82043483)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58507669 69879044) (.lf 68236735 81607233)) (.spT (.lf 58147036 69459624) (.lf 67970964 81142134))) (.spC (.spT (.lf 58052911 69108386) (.lf 67706356 80745416)) (.spT (.lf 57751148 68746116) (.lf 67508191 80349086)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p5 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57580629 68449318) (.lf 67308863 80018029)) (.spT (.lf 57412100 68089174) (.lf 67111862 79624026))) (.spC (.spT (.lf 57244555 67796161) (.lf 66916010 79297350)) (.spT (.lf 57132859 67557467) (.lf 66785442 79036215)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p6 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56968705 67267882) (.lf 66593554 78713649)) (.spT (.lf 56857546 66965369) (.lf 66463616 78388803))) (.spC (.spT (.lf 56487487 66728414) (.lf 66333930 78129559)) (.spT (.lf 56404823 66518593) (.lf 66236856 77903053)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_68_p7 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56294978 66314948) (.lf 66107864 77677237)) (.spT (.lf 56212595 66105842) (.lf 66011121 77451503))) (.spC (.spT (.lf 56130346 65897117) (.lf 65914535 77226178)) (.spT (.lf 56048164 65720689) (.lf 65818028 77033163)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_68 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66694249 79629967) (.lf 77256687 92304892)) (.spT (.lf 65981980 78640233) (.lf 76431615 91179795))) (.spC (.spT (.lf 65108766 77563180) (.lf 75762928 90288984)) (.spT (.lf 64383233 76750610) (.lf 74918671 89334606)))) (.spC (.spC (.spT (.lf 63952943 76312194) (.lf 74081237 88466147)) (.spT (.lf 63331437 75710374) (.lf 73361303 87746212))) (.spC (.spT (.lf 62747288 75144727) (.lf 72684641 87069551)) (.spT (.lf 62167707 74583503) (.lf 72013271 86398181))))) (.spC (.spC (.spC (.spT (.lf 61391009 73714284) (.lf 71436810 85852960)) (.spT (.lf 60853800 73195389) (.lf 70811695 85227845))) (.spC (.spT (.lf 60379524 72634547) (.lf 70259809 84710452)) (.spT (.lf 59938797 72141468) (.lf 69746964 84129227)))) (.spC (.spC (.spT (.lf 59652824 71626883) (.lf 69414196 83557448)) (.spT (.lf 59362119 71177611) (.lf 69075920 83050034))) (.spC (.spT (.lf 59073671 70697737) (.lf 68740271 82512472)) (.spT (.lf 58709629 70274811) (.lf 68472278 82043483)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58507669 69879044) (.lf 68236735 81607233)) (.spT (.lf 58147036 69459624) (.lf 67970964 81142134))) (.spC (.spT (.lf 58052911 69108386) (.lf 67706356 80745416)) (.spT (.lf 57751148 68746116) (.lf 67508191 80349086)))) (.spC (.spC (.spT (.lf 57580629 68449318) (.lf 67308863 80018029)) (.spT (.lf 57412100 68089174) (.lf 67111862 79624026))) (.spC (.spT (.lf 57244555 67796161) (.lf 66916010 79297350)) (.spT (.lf 57132859 67557467) (.lf 66785442 79036215))))) (.spC (.spC (.spC (.spT (.lf 56968705 67267882) (.lf 66593554 78713649)) (.spT (.lf 56857546 66965369) (.lf 66463616 78388803))) (.spC (.spT (.lf 56487487 66728414) (.lf 66333930 78129559)) (.spT (.lf 56404823 66518593) (.lf 66236856 77903053)))) (.spC (.spC (.spT (.lf 56294978 66314948) (.lf 66107864 77677237)) (.spT (.lf 56212595 66105842) (.lf 66011121 77451503))) (.spC (.spT (.lf 56130346 65897117) (.lf 65914535 77226178)) (.spT (.lf 56048164 65720689) (.lf 65818028 77033163))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B3_sub_68_p0 c4_B3_sub_68_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B3_sub_68_p2 c4_B3_sub_68_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B3_sub_68_p4 c4_B3_sub_68_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B3_sub_68_p6 c4_B3_sub_68_p7)))

private theorem c4_B3_sub_69_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 118861627 142802442) (.lf 118861627 142802442)) (.lf 139580626 168428573)) (.spT (.spC (.lf 117018811 139953685) (.lf 117018811 139953685)) (.lf 137416585 165182512))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_69_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 114614703 137630839) (.lf 114614703 137630839)) (.lf 135213659 162455222)) (.spT (.spC (.lf 112822423 135914196) (.lf 112822423 135914196)) (.lf 132793289 160034852))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_69_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 110889713 133661177) (.lf 130819200 158189777)) (.spT (.lf 109223411 132063984) (.lf 128853425 156224002))) (.spC (.spT (.lf 108062333 130822159) (.lf 127483674 154725348)) (.spT (.lf 107326500 129372776) (.lf 126615595 153113200)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_69_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106630123 128078502) (.lf 125794062 151664889)) (.spT (.lf 105866494 127090473) (.lf 125181628 150317533))) (.spC (.spT (.lf 105453756 125960926) (.lf 124693586 149340974)) (.spT (.lf 105182204 125101882) (.lf 124085918 148125637)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_69_p4 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 104879524 124333159) (.lf 123728839 147290658)) (.spT (.lf 104572858 123556132) (.lf 123367059 146446504))) (.spC (.spT (.lf 104128332 122878646) (.lf 123126342 145724354)) (.spT (.lf 104266990 122540565) (.lf 123006219 145123738)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_69 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 118861627 142802442) (.lf 118861627 142802442)) (.lf 139580626 168428573)) (.spT (.spC (.lf 117018811 139953685) (.lf 117018811 139953685)) (.lf 137416585 165182512))) (.spC (.spT (.spC (.lf 114614703 137630839) (.lf 114614703 137630839)) (.lf 135213659 162455222)) (.spT (.spC (.lf 112822423 135914196) (.lf 112822423 135914196)) (.lf 132793289 160034852)))) (.spC (.spC (.spT (.lf 110889713 133661177) (.lf 130819200 158189777)) (.spT (.lf 109223411 132063984) (.lf 128853425 156224002))) (.spC (.spT (.lf 108062333 130822159) (.lf 127483674 154725348)) (.spT (.lf 107326500 129372776) (.lf 126615595 153113200))))) (.spC (.spC (.spC (.spT (.lf 106630123 128078502) (.lf 125794062 151664889)) (.spT (.lf 105866494 127090473) (.lf 125181628 150317533))) (.spC (.spT (.lf 105453756 125960926) (.lf 124693586 149340974)) (.spT (.lf 105182204 125101882) (.lf 124085918 148125637)))) (.spC (.spC (.spT (.lf 104879524 124333159) (.lf 123728839 147290658)) (.spT (.lf 104572858 123556132) (.lf 123367059 146446504))) (.spC (.spT (.lf 104128332 122878646) (.lf 123126342 145724354)) (.spT (.lf 104266990 122540565) (.lf 123006219 145123738)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B3_sub_69_p0 c4_B3_sub_69_p1) c4_B3_sub_69_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B3_sub_69_p3 c4_B3_sub_69_p4))

private theorem c4_B3_sub_70_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 221031924 269168023) (.lf 221031924 269168023)) (.lf 301499767 373063213)) (.spT (.spC (.lf 214714371 260611164) (.lf 214714371 260611164)) (.lf 294238212 361010013))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_70_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 208920962 254650409) (.lf 208920962 254650409)) (.lf 247610029 303011743)) (.spT (.spC (.lf 203893990 249388845) (.lf 203893990 249388845)) (.lf 241652136 297530481))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_70_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 201358809 245032432) (.lf 201358809 245032432)) (.lf 238647477 292575485)) (.spT (.spC (.lf 200181272 242050429) (.lf 200181272 242050429)) (.lf 237251878 288388687))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_70_p3 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 198942286 238998374) (.lf 198942286 238998374)) (.lf 236330512 285156678)) (.spT (.spC (.lf 197900350 236599582) (.lf 197900350 236599582)) (.lf 235639487 282622920))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_70 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 221031924 269168023) (.lf 221031924 269168023)) (.lf 301499767 373063213)) (.spT (.spC (.lf 214714371 260611164) (.lf 214714371 260611164)) (.lf 294238212 361010013))) (.spC (.spT (.spC (.lf 208920962 254650409) (.lf 208920962 254650409)) (.lf 247610029 303011743)) (.spT (.spC (.lf 203893990 249388845) (.lf 203893990 249388845)) (.lf 241652136 297530481)))) (.spC (.spC (.spT (.spC (.lf 201358809 245032432) (.lf 201358809 245032432)) (.lf 238647477 292575485)) (.spT (.spC (.lf 200181272 242050429) (.lf 200181272 242050429)) (.lf 237251878 288388687))) (.spC (.spT (.spC (.lf 198942286 238998374) (.lf 198942286 238998374)) (.lf 236330512 285156678)) (.spT (.spC (.lf 197900350 236599582) (.lf 197900350 236599582)) (.lf 235639487 282622920))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B3_sub_70_p0 c4_B3_sub_70_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B3_sub_70_p2 c4_B3_sub_70_p3))

private theorem c4_B3_sub_71_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 414337534 520909711) (.spT (.lf 371425787 461939351) (.lf 410291269 513626434))) (.spC (.lf 566836765 732874051) (.lf 566836765 732874051))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_71_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 397830859 495479419) (.spT (.lf 355541298 442439149) (.lf 393168778 490817338))) (.lf 547711322 691619284)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_71_p2 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 385775472 479936257) (.spT (.lf 348243361 430016077) (.lf 384268536 477299120))) (.lf 528655276 672823993)) (.spT (.spC (.lf 381748291 469376633) (.lf 382493893 467885429)) (.lf 525569740 657587418))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_71 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 414337534 520909711) (.spT (.lf 371425787 461939351) (.lf 410291269 513626434))) (.spC (.lf 566836765 732874051) (.lf 566836765 732874051))) (.spT (.spC (.lf 397830859 495479419) (.spT (.lf 355541298 442439149) (.lf 393168778 490817338))) (.lf 547711322 691619284))) (.spC (.spT (.spC (.lf 385775472 479936257) (.spT (.lf 348243361 430016077) (.lf 384268536 477299120))) (.lf 528655276 672823993)) (.spT (.spC (.lf 381748291 469376633) (.lf 382493893 467885429)) (.lf 525569740 657587418)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B3_sub_71_p0 c4_B3_sub_71_p1) c4_B3_sub_71_p2)

private theorem c4_B3_sub_72_p0 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 712201515 948199925) (.lf 785877534 1055644119)) (.spT (.lf 691977072 894448424) (.lf 760283821 995423619))) (.spC (.lf 1040787861 1448784084) (.lf 1040787861 1448784084))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_72_p1 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 671676580 870835635) (.lf 741160365 966375839)) (.spT (.lf 662599870 847805718) (.lf 731144684 943482854))) (.spC (.lf 999273487 1341215487) (.lf 999273487 1341215487))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_72 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 712201515 948199925) (.lf 785877534 1055644119)) (.spT (.lf 691977072 894448424) (.lf 760283821 995423619))) (.spC (.lf 1040787861 1448784084) (.lf 1040787861 1448784084))) (.spT (.spC (.spT (.lf 671676580 870835635) (.lf 741160365 966375839)) (.spT (.lf 662599870 847805718) (.lf 731144684 943482854))) (.spC (.lf 999273487 1341215487) (.lf 999273487 1341215487)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B3_sub_72_p0 c4_B3_sub_72_p1)

theorem c4_B3_sub_73 :
    evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1290448986 1888223090) (.lf 1290448986 1888223090)) (.lf 1522068035 2334916970)) (.spT (.lf 1258249684 1731015974) (.lf 1376546662 1929969984))) (.spC (.spT (.lf 1744939876 2788414219) (.lf 1947251745 3250841349)) (.lf 1801871233 2720201788))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s1_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66694249 79629967) (.lf 77256687 92304892)) (.spT (.lf 65981980 78640233) (.lf 76431615 91179795))) (.spC (.spT (.lf 65108766 77563180) (.lf 75762928 90288984)) (.spT (.lf 64383233 76750610) (.lf 74918671 89334606)))) (.spC (.spC (.spT (.lf 63952943 76312194) (.lf 74081237 88466147)) (.spT (.lf 63331437 75710374) (.lf 73361303 87746212))) (.spC (.spT (.lf 62747288 75144727) (.lf 72684641 87069551)) (.spT (.lf 62167707 74583503) (.lf 72013271 86398181))))) (.spC (.spC (.spC (.spT (.lf 61391009 73714284) (.lf 71436810 85852960)) (.spT (.lf 60853800 73195389) (.lf 70811695 85227845))) (.spC (.spT (.lf 60379524 72634547) (.lf 70259809 84710452)) (.spT (.lf 59938797 72141468) (.lf 69746964 84129227)))) (.spC (.spC (.spT (.lf 59652824 71626883) (.lf 69414196 83557448)) (.spT (.lf 59362119 71177611) (.lf 69075920 83050034))) (.spC (.spT (.lf 59073671 70697737) (.lf 68740271 82512472)) (.spT (.lf 58709629 70274811) (.lf 68472278 82043483)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58507669 69879044) (.lf 68236735 81607233)) (.spT (.lf 58147036 69459624) (.lf 67970964 81142134))) (.spC (.spT (.lf 58052911 69108386) (.lf 67706356 80745416)) (.spT (.lf 57751148 68746116) (.lf 67508191 80349086)))) (.spC (.spC (.spT (.lf 57580629 68449318) (.lf 67308863 80018029)) (.spT (.lf 57412100 68089174) (.lf 67111862 79624026))) (.spC (.spT (.lf 57244555 67796161) (.lf 66916010 79297350)) (.spT (.lf 57132859 67557467) (.lf 66785442 79036215))))) (.spC (.spC (.spC (.spT (.lf 56968705 67267882) (.lf 66593554 78713649)) (.spT (.lf 56857546 66965369) (.lf 66463616 78388803))) (.spC (.spT (.lf 56487487 66728414) (.lf 66333930 78129559)) (.spT (.lf 56404823 66518593) (.lf 66236856 77903053)))) (.spC (.spC (.spT (.lf 56294978 66314948) (.lf 66107864 77677237)) (.spT (.lf 56212595 66105842) (.lf 66011121 77451503))) (.spC (.spT (.lf 56130346 65897117) (.lf 65914535 77226178)) (.spT (.lf 56048164 65720689) (.lf 65818028 77033163))))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 118861627 142802442) (.lf 118861627 142802442)) (.lf 139580626 168428573)) (.spT (.spC (.lf 117018811 139953685) (.lf 117018811 139953685)) (.lf 137416585 165182512))) (.spC (.spT (.spC (.lf 114614703 137630839) (.lf 114614703 137630839)) (.lf 135213659 162455222)) (.spT (.spC (.lf 112822423 135914196) (.lf 112822423 135914196)) (.lf 132793289 160034852)))) (.spC (.spC (.spT (.lf 110889713 133661177) (.lf 130819200 158189777)) (.spT (.lf 109223411 132063984) (.lf 128853425 156224002))) (.spC (.spT (.lf 108062333 130822159) (.lf 127483674 154725348)) (.spT (.lf 107326500 129372776) (.lf 126615595 153113200))))) (.spC (.spC (.spC (.spT (.lf 106630123 128078502) (.lf 125794062 151664889)) (.spT (.lf 105866494 127090473) (.lf 125181628 150317533))) (.spC (.spT (.lf 105453756 125960926) (.lf 124693586 149340974)) (.spT (.lf 105182204 125101882) (.lf 124085918 148125637)))) (.spC (.spC (.spT (.lf 104879524 124333159) (.lf 123728839 147290658)) (.spT (.lf 104572858 123556132) (.lf 123367059 146446504))) (.spC (.spT (.lf 104128332 122878646) (.lf 123126342 145724354)) (.spT (.lf 104266990 122540565) (.lf 123006219 145123738)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 221031924 269168023) (.lf 221031924 269168023)) (.lf 301499767 373063213)) (.spT (.spC (.lf 214714371 260611164) (.lf 214714371 260611164)) (.lf 294238212 361010013))) (.spC (.spT (.spC (.lf 208920962 254650409) (.lf 208920962 254650409)) (.lf 247610029 303011743)) (.spT (.spC (.lf 203893990 249388845) (.lf 203893990 249388845)) (.lf 241652136 297530481)))) (.spC (.spC (.spT (.spC (.lf 201358809 245032432) (.lf 201358809 245032432)) (.lf 238647477 292575485)) (.spT (.spC (.lf 200181272 242050429) (.lf 200181272 242050429)) (.lf 237251878 288388687))) (.spC (.spT (.spC (.lf 198942286 238998374) (.lf 198942286 238998374)) (.lf 236330512 285156678)) (.spT (.spC (.lf 197900350 236599582) (.lf 197900350 236599582)) (.lf 235639487 282622920))))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 414337534 520909711) (.spT (.lf 371425787 461939351) (.lf 410291269 513626434))) (.spC (.lf 566836765 732874051) (.lf 566836765 732874051))) (.spT (.spC (.lf 397830859 495479419) (.spT (.lf 355541298 442439149) (.lf 393168778 490817338))) (.lf 547711322 691619284))) (.spC (.spT (.spC (.lf 385775472 479936257) (.spT (.lf 348243361 430016077) (.lf 384268536 477299120))) (.lf 528655276 672823993)) (.spT (.spC (.lf 381748291 469376633) (.lf 382493893 467885429)) (.lf 525569740 657587418)))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 712201515 948199925) (.lf 785877534 1055644119)) (.spT (.lf 691977072 894448424) (.lf 760283821 995423619))) (.spC (.lf 1040787861 1448784084) (.lf 1040787861 1448784084))) (.spT (.spC (.spT (.lf 671676580 870835635) (.lf 741160365 966375839)) (.spT (.lf 662599870 847805718) (.lf 731144684 943482854))) (.spC (.lf 999273487 1341215487) (.lf 999273487 1341215487)))) = true) ∧
    (evalC4Tree fn4_B3_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1290448986 1888223090) (.lf 1290448986 1888223090)) (.lf 1522068035 2334916970)) (.spT (.lf 1258249684 1731015974) (.lf 1376546662 1929969984))) (.spC (.spT (.lf 1744939876 2788414219) (.lf 1947251745 3250841349)) (.lf 1801871233 2720201788))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 8)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B3_sub_68, c4_B3_sub_69, c4_B3_sub_70, c4_B3_sub_71, c4_B3_sub_72, c4_B3_sub_73, c4_B3_bot_s1_1⟩
